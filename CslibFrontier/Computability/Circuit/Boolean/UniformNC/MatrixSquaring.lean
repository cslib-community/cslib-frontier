/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Writer
import CslibFrontier.Computability.Circuit.Boolean.DepthTime
import CslibFrontier.Computability.Circuit.Boolean.RevHeap
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Uniform Boolean matrix-squaring circuits for directed reachability

Given `n` input wires, `V ≥ 1` vertices, and an edge-gate specification `baseGate u v` of depth at
most `1` reading only input wires `< n`, this module builds a fan-in-2 De Morgan circuit
`Cslib.Circuits.Boolean.MatrixSquaring.reachCircuit` computing directed reflexive-transitive
reachability from vertex `s` to vertex `t` via `r = Nat.size V` rounds of repeated Boolean matrix
squaring [Borodin][Borodin1977], [Arora and Barak][AroraBarak09], [Vollmer][Vollmer1999].

Each entry `(u, v)` of round `t + 1` computes `⋁_{k < V} (M_t[u, k] ∧ M_t[k, v])` using a
bottom-up reverse-heap complete binary `OR`-tree on `P = 2 ^ r` leaves (`2 * P - 1` gates in total:
indices `0 ≤ j < P` are leaves, and internal node `P + m` for `0 ≤ m < P - 1` reads children
`2 * m` and `2 * m + 1`, with root at `2 * P - 2`). This gives:

* exact gate count `numGates V = V * V + r * (V * V * (2 * P - 1))` (`size_reachCircuit`);
* depth at most `1 + r * (1 + r) = O((log₂ V + 1)²)` (`depth_reachCircuit_le`);
* exact reachability semantics `Relation.ReflTransGen` (`eval_reachCircuit_eq_true_iff`);
* linear-workspace gate generation (`gateCode_inSpace`) whenever `baseGate` is computable in the
  same space budget; and
* a reusable `WriterSpec`-based logspace emitter `computableInLogSpace_encCircuit` turning any
  polynomially sized linear-workspace gate specification into a `ComputableInLogSpace` circuit
  family `encUnary → encCircuit 1`.

Unlike `CslibFrontier.Computability.Circuit.Boolean.RepeatedSquaring` (whose `squareCircuit`
composes `Unbounded.signature` combinators via `Circuit.pi` and `Circuit.iterate` without diagonal
self-loops or logspace serialization), `reachCircuit` provides a closed-form fan-in-2 De Morgan
`gateCode` with diagonal self-loops and a linear-workspace `WriterSpec` emitter for `L`-uniformity.

## Main definitions

* `Cslib.Circuits.Boolean.MatrixSquaring.roundCount`, `leafCount`, `treeSize`, `roundSize`,
  `numGates`: circuit layout sizes for `V` vertices.
* `Cslib.Circuits.Boolean.MatrixSquaring.matWire`: output wire for entry `(u, v)` after `t`
  squaring rounds.
* `Cslib.Circuits.Boolean.MatrixSquaring.gateCode`: closed-form De Morgan gate at index `i`.
* `Cslib.Circuits.Boolean.MatrixSquaring.baseGateEval`: evaluation of a depth-1 input-reading gate.
* `Cslib.Circuits.Boolean.MatrixSquaring.inputQueryGate`: depth-1 De Morgan gate reading at most
  one input wire `q`.
* `Cslib.Circuits.Boolean.MatrixSquaring.reachCircuit`: the decoded `Circuit signature n 1`.

## Main results

* `Cslib.Circuits.Boolean.MatrixSquaring.code_reachCircuit`, `size_reachCircuit`: exact code and
  gate count of `reachCircuit`.
* `Cslib.Circuits.Boolean.MatrixSquaring.depth_reachCircuit_le`:
  `(reachCircuit ...).depth ≤ 1 + roundCount V * (1 + roundCount V)`.
* `Cslib.Circuits.Boolean.MatrixSquaring.eval_reachCircuit_eq_true_iff`: `reachCircuit` outputs
  `true` iff `t` is reachable from `s` in the directed graph induced by `baseGate` on `x`.
* `Cslib.Circuits.Boolean.MatrixSquaring.roundCount_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.leafCount_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.numGates_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.matWire_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.gateCode_inSpace`: linear-workspace certificates.
* `Cslib.Circuits.Boolean.MatrixSquaring.inputQueryGate_wf`,
  `Cslib.Circuits.Boolean.MatrixSquaring.baseGateEval_inputQueryGate`,
  `Cslib.Circuits.Boolean.MatrixSquaring.inputQueryGate_inSpace`: well-formedness, semantics, and
  linear-workspace computability of single-input query gates.
* `Cslib.Circuits.Boolean.MatrixSquaring.encStepIn_pair_inSpace`,
  `Cslib.Circuits.Boolean.MatrixSquaring.computableInLogSpace_encCircuit_of_chunks`,
  `Cslib.Circuits.Boolean.MatrixSquaring.computableInLogSpace_encCircuit`: reusable logspace
  `Circuit.encCircuit` emitters via `Cslib.Complexity.CircuitValue.WriterSpec`.

## References

* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean.MatrixSquaring

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.CircuitValue
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Layout geometry -/

/-- Number of squaring rounds `r = Nat.size V`, satisfying `V < 2 ^ r` and `1 ≤ r` when `1 ≤ V`. -/
@[expose] def roundCount (V : ℕ) : ℕ := Nat.size V

/-- Number of padded leaves `P = 2 ^ roundCount V` per binary `OR`-tree (`V < P ≤ 2 * V`). -/
@[expose] def leafCount (V : ℕ) : ℕ := 2 ^ roundCount V

/-- Number of gates `2 * P - 1` in one bottom-up reverse-heap `OR`-tree. -/
@[expose] def treeSize (V : ℕ) : ℕ := 2 * leafCount V - 1

/-- Number of gates in one full matrix-squaring round across all `V * V` vertex pairs. -/
@[expose] def roundSize (V : ℕ) : ℕ := V * V * treeSize V

/-- Total number of gates in the `V`-vertex repeated-squaring circuit. -/
@[expose] def numGates (V : ℕ) : ℕ := V * V + roundCount V * roundSize V

/-- Zero-based gate index of base matrix entry `(u, v)`. -/
private def baseGateIdx (V u v : ℕ) : ℕ := u * V + v

/-- Zero-based gate index of node `j` inside the `OR`-tree for round `t` and pair `(u, v)`. -/
private def treeGateIdx (V t u v j : ℕ) : ℕ :=
  V * V + t * roundSize V + (u * V + v) * treeSize V + j

/-- Zero-based gate index storing entry `(u, v)` after `t` squaring rounds
(`0 ≤ t ≤ roundCount V`). -/
private def matGateIdx (V t u v : ℕ) : ℕ :=
  if t = 0 then baseGateIdx V u v else treeGateIdx V (t - 1) u v (treeSize V - 1)

/-- Wire number storing entry `(u, v)` after `t` squaring rounds on an `n`-input circuit. -/
def matWire (n V t u v : ℕ) : ℕ := n + matGateIdx V t u v

attribute [local grind =] treeSize treeGateIdx baseGateIdx matWire

private theorem lt_leafCount (V : ℕ) : V < leafCount V :=
  Nat.lt_size_self V

/-- For `1 ≤ V`, the padded leaf count satisfies `leafCount V ≤ 2 * V`. -/
theorem leafCount_le_two_mul {V : ℕ} (hV : 1 ≤ V) : leafCount V ≤ 2 * V := by
  have hr : 1 ≤ Nat.size V := Nat.size_pos.mpr hV
  have hpred : 2 ^ (Nat.size V - 1) ≤ V := Nat.lt_size.mp (Nat.sub_lt hr Nat.one_pos)
  rw [leafCount, roundCount, ← Nat.sub_add_cancel hr, pow_succ']
  omega

private theorem two_le_leafCount {V : ℕ} (hV : 1 ≤ V) : 2 ≤ leafCount V :=
  Nat.succ_le_of_lt (lt_of_le_of_lt hV (lt_leafCount V))

private theorem treeSize_pos {V : ℕ} (hV : 1 ≤ V) : 1 ≤ treeSize V := by
  have := two_le_leafCount hV
  grind

private theorem baseGateIdx_lt {V u v : ℕ} (hu : u < V) (hv : v < V) :
    baseGateIdx V u v < V * V := by
  dsimp only [baseGateIdx]
  nlinarith

private theorem treeGateIdx_lt_next {V t u v j : ℕ} (hu : u < V) (hv : v < V)
    (hj : j < treeSize V) :
    treeGateIdx V t u v j < V * V + (t + 1) * roundSize V := by
  have : (u * V + v + 1) * treeSize V ≤ V * V * treeSize V :=
    Nat.mul_le_mul_right _ (by nlinarith)
  dsimp only [treeGateIdx, roundSize] at *
  nlinarith

private theorem matGateIdx_lt_round {V t u v : ℕ} (hV : 1 ≤ V) (hu : u < V) (hv : v < V) :
    matGateIdx V t u v < V * V + t * roundSize V := by
  cases t with
  | zero => simpa [matGateIdx] using baseGateIdx_lt hu hv
  | succ t =>
    simpa [matGateIdx] using treeGateIdx_lt_next hu hv (Nat.sub_lt (treeSize_pos hV) Nat.one_pos)

private theorem matGateIdx_lt_numGates {V t u v : ℕ} (hV : 1 ≤ V) (ht : t ≤ roundCount V)
    (hu : u < V) (hv : v < V) :
    matGateIdx V t u v < numGates V :=
  (matGateIdx_lt_round hV hu hv).trans_le
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)

/-! ### Closed-form gate list and decoded circuit -/

/-- Closed-form De Morgan gate at zero-based index `i` in the `V`-vertex repeated-squaring circuit
on `n` inputs, adding reflexive self-loops `(.const true, [])` on the diagonal `u = v`. -/
def gateCode (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) (i : ℕ) : Op × List ℕ :=
  if i < V * V then
    if i / V = i % V then (Op.const true, []) else baseGate (i / V) (i % V)
  else
    let i' := i - V * V
    let t := i' / roundSize V
    let rem := i' % roundSize V
    let pairIdx := rem / treeSize V
    let j := rem % treeSize V
    let u := pairIdx / V
    let v := pairIdx % V
    if j < leafCount V then
      if j < V then
        (Op.and, [matWire n V t u j, matWire n V t j v])
      else
        (Op.const false, [])
    else
      let m := j - leafCount V
      let base := n + V * V + t * roundSize V + pairIdx * treeSize V
      (Op.or, [base + 2 * m, base + 2 * m + 1])

/-- The full list of gates of the repeated-squaring circuit. -/
@[expose] def gates (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) : List (Op × List ℕ) :=
  (List.range (numGates V)).map (gateCode n V baseGate)

@[simp] theorem length_gates (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) :
    (gates n V baseGate).length = numGates V := by
  simp only [gates, List.length_map, List.length_range]

private theorem gateCode_baseGateIdx {n V u v : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) (hv : v < V) :
    gateCode n V baseGate (baseGateIdx V u v) =
      if u = v then (Op.const true, []) else baseGate u v := by
  rw [gateCode, ite_eq_left (baseGateIdx_lt hu hv)]
  simp only [baseGateIdx, Nat.mul_add_div_of_lt u hv, Nat.mul_add_mod_of_lt hv]

private theorem gateCode_treeGateIdx {n V t u v j : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) (hv : v < V) (hj : j < treeSize V) :
    gateCode n V baseGate (treeGateIdx V t u v j) =
      if j < leafCount V then
        if j < V then
          (Op.and, [matWire n V t u j, matWire n V t j v])
        else
          (Op.const false, [])
      else
        let m := j - leafCount V
        let base := n + V * V + t * roundSize V + (u * V + v) * treeSize V
        (Op.or, [base + 2 * m, base + 2 * m + 1]) := by
  have hrem_lt : (u * V + v) * treeSize V + j < roundSize V := by
    have := Nat.mul_le_mul_right (treeSize V) (show u * V + v + 1 ≤ V * V by nlinarith)
    dsimp only [roundSize]
    nlinarith
  simp only [gateCode, show ¬ treeGateIdx V t u v j < V * V by grind, ↓reduceIte,
    show treeGateIdx V t u v j - V * V = t * roundSize V + ((u * V + v) * treeSize V + j) by grind,
    Nat.mul_add_div_of_lt _ hrem_lt, Nat.mul_add_mod_of_lt hrem_lt,
    Nat.mul_add_div_of_lt _ hj, Nat.mul_add_mod_of_lt hj,
    Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv]

/-- Well-formedness hypothesis for a depth-1 input-reading base edge-gate generator on `n` inputs
and `V` vertices. -/
@[expose] def BaseGateWf (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ) : Prop :=
  ∀ u < V, ∀ v < V,
    (baseGate u v).2.length = signature.Arity (baseGate u v).1 ∧
      ∀ w ∈ (baseGate u v).2, w < n

/-- The repeated-squaring gate list is a valid program code whenever `baseGate` satisfies
`BaseGateWf n V`. -/
theorem isCodeFrom_gates {n V : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ}
    (hbase : BaseGateWf n V baseGate) :
    Program.IsCodeFrom signature n 0 (gates n V baseGate) := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  rw [length_gates] at hi
  have hV : 1 ≤ V := by
    rcases eq_or_ne V 0 with rfl | h0
    · simp [numGates, roundSize] at hi
    · omega
  simp only [gates, List.getElem_map, List.getElem_range, Nat.add_zero, gateCode]
  split_ifs with hbase_i hdiag hjP hjV
  · exact ⟨rfl, by simp⟩
  · obtain ⟨hlen, hlt⟩ := hbase _ (Nat.div_lt_of_lt_mul hbase_i) _ (Nat.mod_lt i hV)
    exact ⟨hlen, fun w hw => (hlt w hw).trans_le (Nat.le_add_right _ _)⟩
  · have hrem_lt : (i - V * V) % roundSize V < roundSize V :=
      Nat.mod_lt _ (Nat.mul_pos (Nat.mul_pos hV hV) (treeSize_pos hV))
    have hpair_lt : (i - V * V) % roundSize V / treeSize V < V * V :=
      Nat.div_lt_of_lt_mul (by simpa only [roundSize, Nat.mul_comm] using hrem_lt)
    have h1 := matGateIdx_lt_round (t := (i - V * V) / roundSize V) hV
      (Nat.div_lt_of_lt_mul hpair_lt) hjV
    have h2 := matGateIdx_lt_round (t := (i - V * V) / roundSize V) hV
      hjV (Nat.mod_lt ((i - V * V) % roundSize V / treeSize V) hV)
    have hdm := Nat.div_add_mod' (i - V * V) (roundSize V)
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> grind
  · exact ⟨rfl, by simp⟩
  · have hj_lt : (i - V * V) % roundSize V % treeSize V < treeSize V :=
      Nat.mod_lt _ (treeSize_pos hV)
    have hdm1 := Nat.div_add_mod' (i - V * V) (roundSize V)
    have hdm2 := Nat.div_add_mod' ((i - V * V) % roundSize V) (treeSize V)
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> grind

/-- **The repeated Boolean matrix-squaring circuit** on `n` inputs and `V` vertices, outputting
whether `t` is reachable from `s`. -/
def reachCircuit (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    Circuit signature n 1 :=
  (Circuit.ofCode n 1 (gates n V baseGate, [matWire n V (roundCount V) s t])).get <| by
    have hV : 1 ≤ V := by omega
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_gates hbase, rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    rw [length_gates, matWire]
    exact Nat.add_lt_add_left (matGateIdx_lt_numGates hV le_rfl hs ht) n

/-- Exact serialized code of `reachCircuit`. -/
theorem code_reachCircuit (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    (reachCircuit n V baseGate hbase s t hs ht).code =
      (gates n V baseGate, [matWire n V (roundCount V) s t]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- Exact gate count of `reachCircuit`. -/
theorem size_reachCircuit (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    (reachCircuit n V baseGate hbase s t hs ht).size = numGates V := by
  rw [← Circuit.length_code_fst, code_reachCircuit, length_gates]

/-! ### Depth bound -/

private theorem getElem?_gates {n V : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ} {i : ℕ}
    (hi : i < numGates V) :
    (gates n V baseGate)[i]? = some (gateCode n V baseGate i) := by
  simp only [gates, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem getElem?_gates_base_diag {n V u : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) :
    (gates n V baseGate)[baseGateIdx V u u]? = some (Op.const true, []) := by
  rw [getElem?_gates ((baseGateIdx_lt hu hu).trans_le (Nat.le_add_right _ _)),
    gateCode_baseGateIdx baseGate hu hu, ite_eq_left rfl]

private theorem getElem?_gates_base_offDiag {n V u v : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (hu : u < V) (hv : v < V) (hne : u ≠ v) :
    (gates n V baseGate)[baseGateIdx V u v]? = some (baseGate u v) := by
  rw [getElem?_gates ((baseGateIdx_lt hu hv).trans_le (Nat.le_add_right _ _)),
    gateCode_baseGateIdx baseGate hu hv, ite_eq_right hne]

private theorem getElem?_gates_tree {n V t u v j : ℕ} (baseGate : ℕ → ℕ → Op × List ℕ)
    (ht : t < roundCount V) (hu : u < V) (hv : v < V) (hj : j < treeSize V) :
    (gates n V baseGate)[treeGateIdx V t u v j]? =
      some (if j < leafCount V then
        if j < V then (Op.and, [matWire n V t u j, matWire n V t j v])
        else (Op.const false, [])
      else
        (Op.or, [n + treeGateIdx V t u v (2 * (j - leafCount V)),
          n + treeGateIdx V t u v (2 * (j - leafCount V) + 1)])) := by
  rw [getElem?_gates ((treeGateIdx_lt_next hu hv hj).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)),
    gateCode_treeGateIdx baseGate hu hv hj]
  simp only [treeGateIdx, Nat.add_assoc]

private theorem getD_evalCode_base_offDiag {U : Type*} (I : Interpretation signature U) (d : U)
    {n V u v : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ} {inp : List U}
    (hbase : BaseGateWf n V baseGate) (hinp : inp.length = n)
    (hu : u < V) (hv : v < V) (hne : u ≠ v) :
    (evalCode I d inp (gates n V baseGate)).getD (n + baseGateIdx V u v) d =
      I (baseGate u v).1 fun a => (baseGate u v).2[a.val]?.elim d (inp.getD · d) := by
  subst hinp
  rw [getD_evalCode I d inp (isCodeFrom_gates hbase)
    (getElem?_gates_base_offDiag baseGate hu hv hne)]
  congr 1 with a
  rcases ha : (baseGate u v).2[a.val]? with _ | w
  · rfl
  · exact getD_evalCode_of_lt _ _ _ _ ((hbase u hu v hv).2 w (List.mem_of_getElem? ha))

private theorem evalCode_matWire_succ_ind {U : Type*} (I : Interpretation signature U) (d : U)
    {n V round u v : ℕ} {baseGate : ℕ → ℕ → Op × List ℕ} {inp : List U}
    (hbase : BaseGateWf n V baseGate) (hinp : inp.length = n)
    (hr : round < roundCount V) (hu : u < V) (hv : v < V)
    (P : ℕ → ℕ → U → Prop)
    (hleaf_lt : ∀ q < V,
      P 0 q (I Op.and fun i => if i.val = 0 then
        (evalCode I d inp (gates n V baseGate)).getD (matWire n V round u q) d
      else
        (evalCode I d inp (gates n V baseGate)).getD (matWire n V round q v) d))
    (hleaf_ge : ∀ q < leafCount V, ¬ q < V → P 0 q (I (Op.const false) Fin.elim0))
    (hstep : ∀ lvl, lvl + 1 ≤ roundCount V → ∀ q < 2 ^ (roundCount V - (lvl + 1)),
      ∀ a b, P lvl (2 * q) a → P lvl (2 * q + 1) b →
        P (lvl + 1) q (I Op.or fun i => if i.val = 0 then a else b)) :
    P (roundCount V) 0
      ((evalCode I d inp (gates n V baseGate)).getD (matWire n V (round + 1) u v) d) := by
  subst hinp
  have hV : 1 ≤ V := by omega
  have hwf := isCodeFrom_gates hbase
  have hrec : ∀ lvl ≤ roundCount V, ∀ q < 2 ^ (roundCount V - lvl),
      P lvl q ((evalCode I d inp (gates inp.length V baseGate)).getD
        (inp.length + treeGateIdx V round u v (revHeapNode (roundCount V) lvl q)) d) := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq
      have hqP : q < leafCount V := by simpa only [Nat.sub_zero, leafCount] using hq
      have hq_ts : q < treeSize V := by
        have := two_le_leafCount hV
        grind
      rw [revHeapNode_zero]
      by_cases hqV : q < V
      · rw [getD_evalCode I d inp hwf
          (by simpa [hqP, hqV] using getElem?_gates_tree baseGate hr hu hv hq_ts)]
        convert hleaf_lt q hqV using 2
        exact funext fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl
      · rw [getD_evalCode I d inp hwf
          (by simpa [hqP, hqV] using getElem?_gates_tree baseGate hr hu hv hq_ts)]
        convert hleaf_ge q hqP hqV using 2
    | succ lvl ih =>
      intro q hq
      have hq2 : 2 * q + 1 < 2 ^ (roundCount V - lvl) := by
        rw [show roundCount V - lvl = roundCount V - (lvl + 1) + 1 by omega, pow_succ']
        omega
      have hget := getD_evalCode I d inp hwf (by
        simpa [leafCount, Nat.not_lt.mpr (revHeapNode_succ_ge hlvl)] using
          getElem?_gates_tree baseGate hr hu hv (revHeapNode_lt hq))
      rw [two_mul_revHeapNode_succ_sub hlvl, revHeapNode_add_one] at hget
      rw [hget]
      convert hstep lvl hlvl q hq _ _ (ih (by omega) (2 * q) (by omega))
        (ih (by omega) (2 * q + 1) hq2) using 2
      exact funext fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  have htop : revHeapNode (roundCount V) (roundCount V) 0 = treeSize V - 1 := by
    have : 2 ≤ 2 ^ roundCount V := two_le_leafCount hV
    rw [revHeapNode_top_eq, treeSize, leafCount]
    omega
  simpa only [matWire, matGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, ← htop] using hrec (roundCount V) le_rfl 0 (by simp)

/-- **Quadratic-logarithmic depth bound**: `reachCircuit` has depth at most
`1 + roundCount V * (1 + roundCount V)`. -/
theorem depth_reachCircuit_le (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) :
    (reachCircuit n V baseGate hbase s t hs ht).depth ≤
      1 + roundCount V * (1 + roundCount V) := by
  rw [← depthCode_code, code_reachCircuit]
  have hmat : ∀ round ≤ roundCount V, ∀ u < V, ∀ v < V,
      (wireDepthsCode n (gates n V baseGate)).getD (matWire n V round u v) 0 ≤
        1 + round * (1 + roundCount V) := by
    intro round hround
    induction round with
    | zero =>
      intro u hu v hv
      simp only [Nat.zero_mul, Nat.add_zero]
      by_cases heq : u = v
      · exact heq ▸ (getD_wireDepthsCode_const
          (isCodeFrom_gates hbase) (getElem?_gates_base_diag baseGate hu)).le
      · rw [wireDepthsCode, matWire, matGateIdx, ite_eq_left rfl,
          getD_evalCode_base_offDiag _ _ hbase List.length_replicate hu hv heq]
        simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
        refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
        cases (baseGate u v).2[a.val]? with
        | none => exact le_rfl
        | some w => by_cases hw : w < n <;> simp [List.getD_eq_getElem?_getD, hw]
    | succ round ih =>
      intro u hu v hv
      refine (evalCode_matWire_succ_ind (depthInterpretation (σ := signature) 1) 0
        hbase List.length_replicate hround hu hv
        (fun lvl _ val => val ≤ 1 + round * (1 + roundCount V) + 1 + lvl)
        (fun q hqV => ?_)
        (fun _ _ _ => Nat.le_add_left 1 _)
        (fun _ _ _ _ _ _ ha hb => by
          simp only [depthInterpretation, Fin.foldl_succ, Fin.foldl_zero, Pi.one_apply,
            Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          omega)).trans_eq (by ring)
      have := ih (Nat.le_of_succ_le hround) u hu q hqV
      have := ih (Nat.le_of_succ_le hround) q hqV v hv
      simp only [wireDepthsCode, depthInterpretation, Fin.foldl_succ, Fin.foldl_zero, Pi.one_apply,
        Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at *
      omega
  simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max]
  exact hmat (roundCount V) le_rfl s hs t ht

/-! ### Reachability correctness -/

/-- Evaluation of a single depth-1 base gate on an input bit string `x : BitString n`. -/
@[expose] def baseGateEval {n : ℕ} (x : BitString n) (g : Op × List ℕ) : Bool :=
  interpretation g.1 fun a => g.2[a.val]?.elim false ((List.ofFn x).getD · false)

/-- Depth-1 De Morgan gate computing a function of at most the single input wire `q`: outputs `e0`
on `some false`, `e1` on `some true`, and `eNone` when `q ≥ n`. -/
@[expose] def inputQueryGate (n q : ℕ) (e0 e1 eNone : Bool) : Op × List ℕ :=
  if q < n then
    if e0 then
      if e1 then (Op.const true, []) else (Op.not, [q])
    else
      if e1 then (Op.or, [q, q]) else (Op.const false, [])
  else
    (Op.const eNone, [])

/-- Well-formedness of `inputQueryGate`: exact arity match and all referenced wires `< n`. -/
theorem inputQueryGate_wf (n q : ℕ) (e0 e1 eNone : Bool) :
    (inputQueryGate n q e0 e1 eNone).2.length =
      signature.Arity (inputQueryGate n q e0 e1 eNone).1 ∧
    ∀ w ∈ (inputQueryGate n q e0 e1 eNone).2, w < n := by
  dsimp only [inputQueryGate]
  split_ifs <;> simp [*]

/-- Exact evaluation semantics of `inputQueryGate` on `x : BitString n`. -/
theorem baseGateEval_inputQueryGate {n : ℕ} (x : BitString n) (q : ℕ) (e0 e1 eNone : Bool) :
    baseGateEval x (inputQueryGate n q e0 e1 eNone) =
      match (List.ofFn x)[q]? with
      | some false => e0
      | some true => e1
      | none => eNone := by
  dsimp only [inputQueryGate]
  by_cases hq : q < n
  · simp only [hq, ↓reduceIte, List.getElem?_ofFn, ↓reduceDIte]
    cases hx : x ⟨q, hq⟩ <;> cases e0 <;> cases e1 <;>
      simp [baseGateEval, interpretation, List.getD_eq_getElem?_getD, hq, hx]
  · rw [ite_eq_right hq,
      List.getElem?_eq_none ((List.length_ofFn (f := x)).symm ▸ Nat.le_of_not_lt hq)]
    rfl

/-- **Exact reachability semantics of `reachCircuit`**: the circuit evaluates to `true` on `x` if
and only if `⟨t, ht⟩` is reachable from `⟨s, hs⟩` in the directed graph whose edges are the pairs
`(u, v)` with `baseGateEval x (baseGate u v) = true`. -/
theorem eval_reachCircuit_eq_true_iff (n V : ℕ) (baseGate : ℕ → ℕ → Op × List ℕ)
    (hbase : BaseGateWf n V baseGate) (s t : ℕ) (hs : s < V) (ht : t < V) (x : BitString n) :
    (reachCircuit n V baseGate hbase s t hs ht).eval interpretation x 0 = true ↔
      Relation.ReflTransGen (fun u v : Fin V => baseGateEval x (baseGate u.val v.val) = true)
        ⟨s, hs⟩ ⟨t, ht⟩ := by
  let R : Fin V → Fin V → Prop := fun u v => baseGateEval x (baseGate u.val v.val) = true
  have hmat : ∀ round ≤ roundCount V, ∀ (u v : Fin V),
      (evalCode interpretation false (List.ofFn x) (gates n V baseGate)).getD
          (matWire n V round u.val v.val) false = true ↔
        Relation.RelatesWithinSteps R u v (2 ^ round) := by
    intro round hround
    induction round with
    | zero =>
      intro u v
      rw [pow_zero, Relation.RelatesWithinSteps.one_iff]
      by_cases heq : u = v
      · subst heq
        exact ⟨fun _ => .refl, fun _ => by
          simpa only [List.length_ofFn, matWire, matGateIdx, ↓reduceIte] using
            getD_evalCode_const (x := List.ofFn x)
              (by simpa only [List.length_ofFn] using isCodeFrom_gates hbase)
              (getElem?_gates_base_diag baseGate u.isLt)⟩
      · rw [matWire, matGateIdx, ite_eq_left rfl,
          getD_evalCode_base_offDiag _ _ hbase List.length_ofFn u.isLt v.isLt
            (Fin.val_ne_of_ne heq)]
        exact ⟨fun h => .single (r := R) h, fun h => by
          cases h with | refl => exact absurd rfl heq | single hr => exact hr⟩
    | succ round ih =>
      intro u v
      have hres := evalCode_matWire_succ_ind interpretation false (inp := List.ofFn x)
        hbase List.length_ofFn hround u.isLt v.isLt
        (fun lvl q val => val = true ↔
          ∃ w : Fin V, q * 2 ^ lvl ≤ w.val ∧ w.val < (q + 1) * 2 ^ lvl ∧
            Relation.RelatesWithinSteps R u w (2 ^ round) ∧
            Relation.RelatesWithinSteps R w v (2 ^ round))
        (fun q hqV => by
          simp only [interpretation, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
            Bool.and_eq_true, pow_zero, mul_one, ih (Nat.le_of_succ_le hround) u ⟨q, hqV⟩,
            ih (Nat.le_of_succ_le hround) ⟨q, hqV⟩ v]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨q, hqV⟩, le_rfl, Nat.lt_succ_self q, h1, h2⟩,
            fun ⟨w, hlo, hhi, h1, h2⟩ =>
              (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hhi) hlo) : w = ⟨q, hqV⟩) ▸ ⟨h1, h2⟩⟩)
        (fun q _ hqV => ⟨by simp [interpretation],
          fun ⟨w, hlo, _, _⟩ => absurd (lt_of_le_of_lt (by simpa using hlo) w.isLt) hqV⟩)
        (fun lvl _ q _ a b ha hb => by
          change (a || b) = true ↔ _
          rw [Bool.or_eq_true, ha, hb, pow_succ']
          refine ⟨by rintro (⟨w, hlo, hhi, h1, h2⟩ | ⟨w, hlo, hhi, h1, h2⟩) <;>
              exact ⟨w, by nlinarith, by nlinarith, h1, h2⟩, fun ⟨w, hlo, hhi, h1, h2⟩ =>
            (lt_or_ge w.val ((2 * q + 1) * 2 ^ lvl)).imp
              (fun h => ⟨w, by nlinarith, h, h1, h2⟩) (fun h => ⟨w, h, by nlinarith, h1, h2⟩)⟩)
      rw [hres, Relation.RelatesWithinSteps.two_pow_succ_iff]
      exact ⟨fun ⟨w, _, _, h1, h2⟩ => ⟨w, h1, h2⟩,
        fun ⟨w, h1, h2⟩ =>
          ⟨w, by simp, by simpa [leafCount] using w.isLt.trans (lt_leafCount V), h1, h2⟩⟩
  have hcode := code_reachCircuit n V baseGate hbase s t hs ht
  rw [Circuit.eval_eq_getD _ interpretation false x 0,
    show ((reachCircuit n V baseGate hbase s t hs ht).outputs 0).toNat =
      matWire n V (roundCount V) s t by simpa [Circuit.code] using congrArg Prod.snd hcode,
    congrArg Prod.fst hcode]
  exact (hmat (roundCount V) le_rfl ⟨s, hs⟩ ⟨t, ht⟩).trans
    (Relation.reflTransGen_iff_relatesWithinSteps (N := 2 ^ roundCount V)
      ((Nat.card_fin V).trans_le ((lt_leafCount V).le.trans (Nat.le_succ _)))).symm

/-! ### Linear-workspace certificates -/

section Space

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- Computing `roundCount (V x) = Nat.size (V x)` preserves a space budget. -/
@[local fun_prop]
theorem roundCount_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => roundCount (V x)) encIn encNat Bs := by
  space [roundCount]

/-- Computing `leafCount (V x) = 2 ^ Nat.size (V x)` preserves a space budget covering `V x`. -/
@[local fun_prop]
theorem leafCount_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => leafCount (V x)) encIn encNat Bs := by
  refine budget_natPow_variable (budget_const 2) (roundCount_inSpace hV) ?_
  obtain ⟨c, hc⟩ := hV.length_le
  refine ⟨3 * c + 4, fun x => ?_⟩
  have := hc x
  have := Nat.size_le_self (Nat.size (V x))
  simp only [roundCount, length_encNat_eq_size, show (encNat 2).length = 2 by decide] at *
  nlinarith

/-- Computing `treeSize (V x)` preserves a space budget. -/
@[local fun_prop]
private theorem treeSize_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => treeSize (V x)) encIn encNat Bs := by
  space [treeSize]

/-- Computing `roundSize (V x)` preserves a space budget. -/
@[local fun_prop]
private theorem roundSize_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => roundSize (V x)) encIn encNat Bs := by
  space [roundSize]

/-- Computing `numGates (V x)` preserves a space budget. -/
theorem numGates_inSpace {V : α → ℕ} (hV : ComputableInSpaceWithOutput V encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => numGates (V x)) encIn encNat Bs := by
  space [numGates]

/-- Computing `matWire (n x) (V x) (t x) (u x) (v x)` preserves a space budget. -/
@[local fun_prop]
theorem matWire_inSpace {n V t u v : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
    (ht : ComputableInSpaceWithOutput t encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => matWire (n x) (V x) (t x) (u x) (v x)) encIn encNat Bs :=
      by
  space [matWire, matGateIdx, baseGateIdx, treeGateIdx]

/-- Computing `inputQueryGate` in `encGate` preserves a space budget. -/
theorem inputQueryGate_inSpace {n q : α → ℕ} {e0 e1 eNone : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
      (hq : ComputableInSpaceWithOutput q encIn encNat Bs)
    (he0 : ComputableInSpaceWithOutput e0 encIn encBool Bs)
      (he1 : ComputableInSpaceWithOutput e1 encIn encBool Bs)
    (heNone : ComputableInSpaceWithOutput eNone encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => inputQueryGate (n x) (q x) (e0 x) (e1 x) (eNone x))
      encIn encGate Bs := by
  space [inputQueryGate]

/-- **Linear-workspace certificate for `gateCode`**: whenever `n`, `V`, `i`, and the base edge-gate
generator are computable within budget `Bs`, `gateCode` is computable within budget `Bs`. -/
theorem gateCode_inSpace {n V i : α → ℕ} {baseGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs)
    (hbase : ComputableInSpaceWithOutput (fun x => baseGate (n x) (i x / V x) (i x % V x))
      encIn encGate Bs) :
    ComputableInSpaceWithOutput (fun x => gateCode (n x) (V x) (baseGate (n x)) (i x))
      encIn encGate Bs := by
  space [gateCode]

/-! ### Reusable logspace `Circuit.encCircuit` emitters -/

/-- Extracting `(n, i)` from a `WriterSpec.encStepIn` input within the writer's space budget
`wBudget p.1`. -/
theorem encStepIn_pair_inSpace :
    ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2)
      WriterSpec.encStepIn (encProd encNat encNat) (fun p => wBudget p.1) := by
  have hin : (fun p : (ℕ × ℕ × ℕ) × Bool => (encProd encNat3 encBool p).length) ≼
      fun p => wBudget p.1 := .of_le_linear 2 0 fun p => by enc_len [wBudget]
  exact snd' ((ComputableInSpaceWithOutput.fst encNat3 encBool).weaken hin)

/-- **Signature-polymorphic logspace uniformity from chunk emitters**: if a family of single-output
circuits `C n` over any gate signature `(σ', encOp')` has serialized gate list `gs n` whose
doubled delimited encoding splits into polynomially many linear-workspace chunks `chunkFn n i`,
and whose output wire `outW n` is computable in the same workspace budget `wBudget`, then
`1^n ↦ ⟨n, C n⟩` is computable in deterministic logarithmic space
(`encUnary → Circuit.encCircuit encOp' 1`). -/
theorem computableInLogSpace_encCircuit_of_chunks {σ' : Signature}
    (encOp' : σ'.Op ↪ List Bool) (C : ∀ n, Circuit σ' n 1)
    (gs : ℕ → List (σ'.Op × List ℕ)) (numC : ℕ → ℕ) (chunkFn : ℕ → ℕ → List Bool) (outW : ℕ → ℕ)
    (hcode : ∀ n, (C n).code = (gs n, [outW n]))
    (hchunks : ∀ n, ((List.range (numC n)).map (chunkFn n)).flatten =
      ((gs n).map fun g => doubled (Cslib.Encoding.delimit (Circuit.encGate encOp' g))).flatten)
    (hpoly : PolynomiallyBounded numC)
    (hnumC : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => numC p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hchunk : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => chunkFn p.1.2.1 p.1.2.2)
      WriterSpec.encStepIn encBits fun p => wBudget p.1)
    (houtW : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => outW p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ' n 1))
      encUnary (Circuit.encCircuit encOp' 1) := by
  have hweaken {β : Type} {encB : β ↪ List Bool} {f : (ℕ × ℕ × ℕ) × Bool → β}
      (hf : ComputableInSpaceWithOutput f WriterSpec.encStepIn encB fun p => wBudget p.1) :
      ComputableInSpaceWithOutput f WriterSpec.encStepIn encB fun p =>
        (WriterSpec.encStepIn p).length :=
    hf.weaken (.of_le fun p => by enc_len [wBudget, WriterSpec.encStepIn])
  have hin1 : ComputableInSpaceWithOutput (fun n : ℕ => ((0, n, 0), false))
      encNat WriterSpec.encStepIn fun n => (encNat n).length := by space
  have hin2 : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => ((0, p.1, p.2), false))
      (encProd encNat encNat) WriterSpec.encStepIn fun p => (encProd encNat encNat p).length := by
    space
  have hnumC' := budget_comp_linear (hweaken hnumC) hin1
  have hchunk' := budget_comp_linear (hweaken hchunk) hin2
  have houtW' := budget_comp_linear (hweaken houtW) hin1
  exact Circuit.computableInLogSpace_encCircuit_of_chunks encOp' C gs numC chunkFn outW
    hcode
    (fun n => by
      rw [hchunks n, delimit_eq_doubled, show encList (Circuit.encGate encOp') (gs n) =
        ((gs n).map fun g => Cslib.Encoding.delimit (Circuit.encGate encOp' g)).flatten from
        List.flatMap_def .., doubled_flatten, List.map_map]
      rfl)
    hpoly hnumC' hchunk' houtW'

/-- **Logspace uniformity from linear-workspace gate specifications**: if a family of single-output
De Morgan circuits `C n` has polynomially many gates `numG n` whose serialized gate `gCode n i` and
output wire `outW n` are computable in space linear in the binary lengths of `n` and `i`, then
`1^n ↦ ⟨n, C n⟩` is computable in deterministic logarithmic space (`encUnary → encCircuit 1`). -/
theorem computableInLogSpace_encCircuit (C : ∀ n, Circuit signature n 1)
    (numG : ℕ → ℕ) (gCode : ℕ → ℕ → Op × List ℕ) (outW : ℕ → ℕ)
    (hcode : ∀ n, (C n).code = ((List.range (numG n)).map (gCode n), [outW n]))
    (hpoly : PolynomiallyBounded numG)
    (hnumG : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => numG p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hgCode : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => gCode p.1.2.1 p.1.2.2)
      WriterSpec.encStepIn encGate fun p => wBudget p.1)
    (houtW : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => outW p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) :=
  computableInLogSpace_encCircuit_of_chunks (σ' := signature) encOp C
    (fun n => (List.range (numG n)).map (gCode n)) numG
    (fun n i => doubled (Cslib.Encoding.delimit (Circuit.encGate encOp (gCode n i)))) outW
    hcode (fun n => by simp only [List.map_map, Function.comp_def]) hpoly hnumG
    ((budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
      (budget_comp_linear (ComputableInSpaceWithOutput.delimit encGate) hgCode)).of_enc_eq
      fun _ => rfl)
    houtW

end Space

end Cslib.Circuits.Boolean.MatrixSquaring
