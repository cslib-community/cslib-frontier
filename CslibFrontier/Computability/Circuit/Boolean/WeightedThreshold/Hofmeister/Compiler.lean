/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.SinglePrime
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable DAG-shared depth-`d` Hofmeister compiler (`THR^d → MAJ^{d+1}`)

Formalizes the executable polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) single-prime
DAG-shared Hofmeister weight-reduction compiler from binary-encoded depth-`d` integer-weight
threshold circuits (`Circuit IntThreshold.signature n 1`) to unweighted depth-`(d + 1)` threshold
circuits (`Circuit Threshold.signature n 1`) and majority circuits
(`Circuit Unbounded.extSignature n 1`):

* Each source gate at raw depth `ℓ ∈ {1, …, d}` is compiled once per DAG node into a precision-`t_ℓ`
  dual-pair bundle of unweighted `Threshold` gates (`hofEmitGateBundle`), with skip-wire exact
  collapse pairs (`collapseBlocks`) materialized one layer later so every fan-in wire of a layer-`ℓ`
  gate comes either from an exact pair (depth `≤ ℓ - 2`) or a precision-`t_{ℓ - 1}` bundle
  (depth `ℓ - 1`), handled via `signed_perturbation_threshold_iff`.
* For circuits of depth `≤ d`, `compileIntThrDepth d` preserves exact Boolean evaluation
  (`eval_compileIntThrDepth`), achieves `thresholdCost`-depth `≤ d + 1`
  (`thresholdDepth_compileIntThrDepth_le`) and raw depth `≤ d + 2` (`depth_compileIntThrDepth_le`),
  satisfies the `O(d)`-degree gate-count and wire-count bounds `hofDagSizeBound` and
  `hofDagWireBound` (`size_compileIntThrDepth_le`, `totalFanIn_compileIntThrDepth_le`), and runs
  in native `MultiTapeTM` polynomial time (`computableInPolyTime_compileIntThrDepth`).
* Composing with `thresholdToMajoritySigma` yields `compileIntThrDepthMajority d` targeting
  `Unbounded.extSignature` (`majority`) with `extMajorityCost`-depth `≤ d + 1`, raw depth
  `≤ 2 * (d + 2)`, and polynomial-time computability.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepth`: executable DAG-shared depth-`d`
  Hofmeister compiler targeting unweighted `Threshold.signature`.
* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepthMajority`: composed compiler
  targeting `Unbounded.extSignature` (`majority`).

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdDepth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.totalFanIn_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepth`.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepthMajority`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majorityDepth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepthMajority`.

## References

* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*, COCOON 1996,
  LNCS 1090, pp. 136–141][Hofmeister1996]
* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*,
  Computational Complexity 2(4), 1992, pp. 277–300][GoldmannHastadRazborov1992]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Turing.MultiTapeTM

/-! ### 1. Executable DAG-shared layer compiler definitions -/

/-- Maximum bit-width across a raw `IntThreshold` gate list. -/
private def hofRawMaxBitWidth (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (intThresholdBitWidth g.fst)) 0

/-- Maximum arity across a raw `IntThreshold` gate list. -/
private def hofRawMaxFanIn (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc g.fst.arity) 0

/-- Maximum collision bound `hofCollisionBound g.arity B` across a raw gate list. -/
private def hofRawMaxCollision (B : ℕ) (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (hofCollisionBound g.fst.arity B)) 0

/-- Prefix sums starting at `start` of a list of block lengths. -/
private def hofPrefixSums (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | sz :: rest => start :: hofPrefixSums (start + sz) rest

/-- Emit a single unweighted `.threshold` gate implementing `∑ i, α_i * y_{ws[i]} ≥ θ` at layer
`ℓ ≥ 1`, reading exact literal pairs from `exactTab` for depth `≤ ℓ - 2` and precision-`tPrev`
bundles from `bundleTab` for depth `ℓ - 1`. -/
private def hofEmitSignedGate (ℓ tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (ws : List ℕ) (weights : List ℤ) (θ : ℤ) :
    Threshold.Op × List ℕ :=
  let pairs := ws.zip weights
  let allWires : List ℕ :=
    pairs.flatMap fun p =>
      let u := p.fst
      let α := p.snd
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := bundleTab.getD u (0, 0)
        let lane :=
          if 0 ≤ α then (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx
          else (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1
        (List.replicate α.natAbs lane).flatten
      else
        let ex := exactTab.getD u (0, 0)
        let w : ℤ := (tPrev : ℤ) * α
        if 0 ≤ w then List.replicate w.natAbs ex.fst else List.replicate w.natAbs ex.snd
  let adj : ℤ :=
    (pairs.map fun p =>
      let u := p.fst
      let α := p.snd
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        ((α.natAbs * (bundleTab.getD u (0, 0)).snd : ℕ) : ℤ)
      else
        let w : ℤ := (tPrev : ℤ) * α
        if 0 ≤ w then 0 else (w.natAbs : ℤ)).sum
  let M := allWires.length
  let rhs : ℤ := (tPrev : ℤ) * θ - (errMargin : ℤ) + adj
  let cutoff : ℕ := if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat
  (.threshold M cutoff, allWires)

/-- Emit the `4 * t * J * (k + 1) ^ 2` dual-pair unweighted `.threshold` gates for a single
`IntThreshold` gate at layer `ℓ`. -/
private def hofEmitGateBundle (ℓ B t tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    List (Threshold.Op × List ℕ) :=
  let k := op.arity
  let J := hofShiftCount k B
  let P := hofPrimePool k t
  let c0 := hofCoeff0 k op.bias
  let cw := List.ofFn fun i => hofCoeffW k (op.weight i)
  P.flatMap fun (p : ℕ) =>
    (List.range J).flatMap fun (j : ℕ) =>
      let r0 : ℕ := (hofMixedCoeff k c0 j % (p : ℤ)).toNat
      let posW : List ℤ := cw.map fun c => ((hofMixedCoeff k c j % (p : ℤ)).toNat : ℤ)
      let negW : List ℤ := posW.map fun r => -r
      (List.range (k + 1)).flatMap fun (idx : ℕ) =>
        let lo : ℕ := hofIntervalLo k (idx + 1)
        let hi : ℕ := hofIntervalHi k (idx + 1)
        (List.range (k + 1)).flatMap fun (q : ℕ) =>
          let θPos : ℤ := ((q * p + lo : ℕ) : ℤ) - (r0 : ℤ)
          let θNeg : ℤ := (r0 : ℤ) - ((q * p + hi : ℕ) : ℤ)
          [hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW θPos,
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW (1 - θPos),
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW θNeg,
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW (1 - θNeg)]

/-- Mutable layer-by-layer compilation state across layers `0, 1, …, d`. -/
private structure HofLayerState where
  /-- Accumulated unweighted `Threshold` gates emitted so far. -/
  accGates : List (Threshold.Op × List ℕ)
  /-- Exact `(posWire, negWire)` literal pair for each original wire `u < n + s`. -/
  exactTab : List (ℕ × ℕ)
  /-- Layer-`ℓ` bundle descriptor `(baseWire, offset)` for each original wire `u < n + s`. -/
  bundleTab : List (ℕ × ℕ)

/-- Emit one parallel threshold layer `ℓ` (`1 ≤ ℓ ≤ d`): skip-wire exact collapse pairs for
depth-`(ℓ - 1)` gates (when `2 ≤ ℓ`) together with precision-`tCur` Hofmeister bundles for all
depth-`ℓ` gates. -/
private def hofEmitLayer (n B E ℓ tCur tPrev errMargin : ℕ)
    (gates : List (IntThreshold.Op × List ℕ)) (depthTab : List ℕ)
    (st : HofLayerState) : HofLayerState :=
  let s := gates.length
  let startCollapse := n + st.accGates.length
  let collapseBlocks : List (List (Threshold.Op × List ℕ)) :=
    (List.range s).map fun g =>
      let u := n + g
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := st.bundleTab.getD u (0, 0)
        [(.threshold (2 * b.snd) (b.snd + E + 1),
          (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
         (.threshold (2 * b.snd) (b.snd - E),
          (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)]
      else []
  let collapseBases := hofPrefixSums startCollapse (collapseBlocks.map List.length)
  let collapseFlat := collapseBlocks.flatten
  let exactGatesPart : List (ℕ × ℕ) :=
    (List.range s).map fun g =>
      let u := n + g
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := collapseBases.getD g 0
        (b, b + 1)
      else st.exactTab.getD u (0, 0)
  let exactTab' := st.exactTab.take n ++ exactGatesPart
  let startBundle := startCollapse + collapseFlat.length
  let bundleBlocks : List (List (Threshold.Op × List ℕ)) :=
    gates.zipIdx.map fun ((op, ws), g) =>
      if depthTab.getD (n + g) 0 = ℓ then
        hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab st.exactTab st.bundleTab op ws
      else []
  let bundleBases := hofPrefixSums startBundle (bundleBlocks.map List.length)
  let bundleFlat := bundleBlocks.flatten
  let bundleGatesPart : List (ℕ × ℕ) :=
    gates.zipIdx.map fun ((op, _), g) =>
      if depthTab.getD (n + g) 0 = ℓ then
        (bundleBases.getD g 0, tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2)
      else (0, 0)
  let bundleTab' := List.replicate n (0, 0) ++ bundleGatesPart
  ⟨st.accGates ++ collapseFlat ++ bundleFlat, exactTab', bundleTab'⟩

/-- Emit layers `1, 2, …, m` of a depth-`d` compilation (`m ≤ d`). -/
private def hofEmitLayers (d n K B E : ℕ) (gates : List (IntThreshold.Op × List ℕ))
    (depthTab : List ℕ) : ℕ → HofLayerState
  | 0 =>
    ⟨(List.range n).map fun i => (.not, [i]),
     (List.range n).map (fun i => (i, n + i)) ++ List.replicate gates.length (0, 0),
     List.replicate (n + gates.length) (0, 0)⟩
  | m + 1 =>
    let prev := hofEmitLayers d n K B E gates depthTab m
    let ℓ := m + 1
    let tCur := hofLayerPrecision K E (d - ℓ)
    let tPrev := if ℓ = 1 then 1 else hofLayerPrecision K E (d - m)
    let errMargin := if ℓ = 1 then 0 else hofLayerWeightCap K E (d - ℓ) * E
    hofEmitLayer n B E ℓ tCur tPrev errMargin gates depthTab prev

/-- Raw circuit code emitted by the DAG-shared depth-`d` Hofmeister compiler. Falls back to the
1-gate constant `false` circuit `[(.threshold 0 1, [])]` on depth `> d`. -/
private def compileIntThrCode (d n : ℕ) (gates : List (IntThreshold.Op × List ℕ)) (outs : List ℕ) :
    List (Threshold.Op × List ℕ) × List ℕ :=
  let depthTab := Circuit.rawDepthTable (σ := IntThreshold.signature) n gates
  let outWire := outs.getD 0 0
  let outDepth := depthTab.getD outWire 0
  if d < outDepth then
    ([(.threshold 0 1, [])], [n])
  else if outDepth = 0 then
    if outWire < n then ([], [outWire]) else ([(.threshold 0 1, [])], [n])
  else
    let B := hofRawMaxBitWidth gates
    let K := hofRawMaxFanIn gates
    let E := hofRawMaxCollision B gates
    let st := hofEmitLayers d n K B E gates depthTab d
    if outDepth = d then
      let b := st.bundleTab.getD outWire (0, 0)
      let posWires := (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx
      (st.accGates ++ [(.threshold (2 * b.snd) (b.snd + E + 1), posWires)],
        [n + st.accGates.length])
    else
      (st.accGates, [(st.exactTab.getD outWire (0, 0)).fst])

/-! ### 2. Metadata, prefix-sum, and signed-gate/bundle correctness helpers -/

private theorem hofRawMaxBitWidth_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m) :
    hofRawMaxBitWidth c.code.1 = intThresholdMaxBitWidth c := by
  unfold hofRawMaxBitWidth intThresholdMaxBitWidth
  rw [← List.foldl_map]
  change ((c.program.code.map fun g => intThresholdBitWidth g.1).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]; rfl

private theorem hofRawMaxFanIn_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m) :
    hofRawMaxFanIn c.code.1 = intThresholdMaxFanIn c := by
  unfold hofRawMaxFanIn intThresholdMaxFanIn
  rw [← List.foldl_map]
  change ((c.program.code.map fun g => g.1.arity).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]; rfl

private theorem intThresholdBitWidth_le_hofRawMaxBitWidth
    {gates : List (IntThreshold.Op × List ℕ)} {g : IntThreshold.Op × List ℕ} (hg : g ∈ gates) :
    intThresholdBitWidth g.1 ≤ hofRawMaxBitWidth gates := by
  unfold hofRawMaxBitWidth; rw [← List.foldl_map]
  exact List.mem_le_foldl_max (List.mem_map_of_mem (f := fun g => intThresholdBitWidth g.1) hg)

private theorem arity_le_hofRawMaxFanIn
    {gates : List (IntThreshold.Op × List ℕ)} {g : IntThreshold.Op × List ℕ} (hg : g ∈ gates) :
    g.1.arity ≤ hofRawMaxFanIn gates := by
  unfold hofRawMaxFanIn; rw [← List.foldl_map]
  exact List.mem_le_foldl_max (List.mem_map_of_mem (f := fun g => g.1.arity) hg)

private theorem hofCollisionBound_le_hofRawMaxCollision (B : ℕ)
    {gates : List (IntThreshold.Op × List ℕ)} {op : IntThreshold.Op} {ws : List ℕ}
    (hg : (op, ws) ∈ gates) :
    hofCollisionBound op.arity B ≤ hofRawMaxCollision B gates := by
  unfold hofRawMaxCollision
  rw [← List.foldl_map]
  have hmem : hofCollisionBound op.arity B ∈
      gates.map (fun g => hofCollisionBound g.1.arity B) :=
    List.mem_map.mpr ⟨(op, ws), hg, rfl⟩
  exact List.mem_le_foldl_max hmem

private theorem hofRawMaxCollision_le_cap (B : ℕ) (gates : List (IntThreshold.Op × List ℕ)) :
    hofRawMaxCollision B gates ≤ hofCollisionCap (hofRawMaxFanIn gates) B := by
  unfold hofRawMaxCollision; rw [← List.foldl_map]
  refine List.foldl_max_le (Nat.zero_le _) fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact hofCollisionBound_le_cap (arity_le_hofRawMaxFanIn hg)

private theorem hofPrimeFloor_mono {a b : ℕ} (h : a ≤ b) : hofPrimeFloor a ≤ hofPrimeFloor b :=
  Nat.mul_le_mul (by omega) (by omega)

private theorem hofShiftCount_mono {a b B : ℕ} (h : a ≤ b) :
    hofShiftCount a B ≤ hofShiftCount b B := by
  unfold hofShiftCount
  have := Nat.log_mono_right (b := 2) (show 3 * a + 6 ≤ 3 * b + 6 by omega)
  omega

private theorem hofLayerPrecision_ge (K E r : ℕ) : E + 1 ≤ hofLayerPrecision K E r := by
  cases r <;> [exact le_rfl; exact le_max_left _ _]

private theorem hofLayerPrecision_step_ge (K E r : ℕ) :
    2 * hofLayerWeightCap K E r * E + 1 ≤ hofLayerPrecision K E (r + 1) :=
  le_max_right _ _

private theorem hofLayerPrecision_mono_step (K E r : ℕ) :
    hofLayerPrecision K E r ≤ hofLayerPrecision K E (r + 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · induction r <;> simp [hofLayerPrecision]
  · rcases Nat.eq_zero_or_pos E with rfl | hE
    · induction r <;> simp [hofLayerPrecision]
    · set t := hofLayerPrecision K E r
      have hch : t ≤ hofChebyshevBound (hofPrimeFloor K + t) := by
        unfold hofChebyshevBound
        have := Nat.le_mul_of_pos_right (hofPrimeFloor K + t + 1)
          (by omega : 1 ≤ 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4)
        omega
      have htE : t ≤ K * hofChebyshevBound (hofPrimeFloor K + t) * E :=
        (hch.trans (Nat.le_mul_of_pos_left _ hK)).trans (Nat.le_mul_of_pos_right _ hE)
      exact (by linarith : t ≤ 2 * (K * hofChebyshevBound (hofPrimeFloor K + t)) * E + 1).trans
        (le_max_right _ _)

private theorem hofLayerPrecision_mono {K E r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hofLayerPrecision K E r₁ ≤ hofLayerPrecision K E r₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => simp
  | succ m ih => exact (ih (Nat.le_add_right r₁ m)).trans (hofLayerPrecision_mono_step K E (r₁ + m))

private theorem length_hofPrefixSums (start : ℕ) (ls : List ℕ) :
    (hofPrefixSums start ls).length = ls.length := by
  induction ls generalizing start with
  | nil => rfl
  | cons sz rest ih => simp only [hofPrefixSums, List.length_cons, ih]

private theorem getD_hofPrefixSums (start : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < ls.length) :
    (hofPrefixSums start ls).getD i 0 = start + (ls.take i).sum := by
  induction ls generalizing start i with
  | nil => simp at hi
  | cons sz rest ih =>
    cases i with
    | zero => simp [hofPrefixSums]
    | succ j =>
      simp only [hofPrefixSums, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (start + sz) (by simpa using hi)]; omega

private theorem getElem?_flatten_block {α : Type*} (blocks : List (List α))
    {i r : ℕ} (hi : i < blocks.length) (hr : r < blocks[i].length) :
    blocks.flatten[((blocks.map List.length).take i).sum + r]? = some blocks[i][r] := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons blk rest ih =>
    cases i with
    | zero =>
      simp only [List.flatten_cons, List.map_cons, List.take_zero, List.sum_nil, zero_add,
        List.getElem_cons_zero] at hr ⊢
      rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
    | succ j =>
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ] at hr ⊢
      rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (by simpa using hi) hr

private theorem eval_threshold_rawGate (ev : List Bool) (ws : List ℕ) (cutoff : ℕ) :
    Threshold.interpretation (.threshold ws.length cutoff)
      (fun a => ws[a.val]?.elim false (ev.getD · false)) =
      decide (cutoff ≤ (ws.map fun w => (ev.getD w false).toNat).sum) := by
  simp only [Threshold.interpretation_threshold, threshold_apply, BitString.weight_eq_sum_toNat]
  congr 2; rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun i _ h₂ => by
    have hi : i < ws.length := by simpa using h₂
    simp

private theorem decide_cutoff_eq (M : ℕ) (rhs : ℤ) {s : ℕ} (hs : s ≤ M) :
    decide ((if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat) ≤ s) =
      decide (rhs ≤ (s : ℤ)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with h1 h2
  · simp only [Nat.zero_le, true_iff]; omega
  · constructor <;> intro h <;> omega
  · have : (rhs.toNat : ℤ) = rhs := Int.toNat_of_nonneg (by omega); omega

private theorem sum_map_toNat_le_length (ev : List Bool) (ws : List ℕ) :
    (ws.map fun w => (ev.getD w false).toNat).sum ≤ ws.length := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases ev.getD w false <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem sum_map_toNat_neg_pair (ev : List Bool) (base off : ℕ)
    (hneg : ∀ idx < 2 * off, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) :
    (((List.range (2 * off)).map fun idx => base + 2 * idx + 1).map fun w =>
        (ev.getD w false).toNat).sum +
      (((List.range (2 * off)).map fun idx => base + 2 * idx).map fun w =>
        (ev.getD w false).toNat).sum = 2 * off := by
  suffices ∀ m,
      (∀ idx < m, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) →
      (((List.range m).map fun idx => base + 2 * idx + 1).map fun w =>
          (ev.getD w false).toNat).sum +
        (((List.range m).map fun idx => base + 2 * idx).map fun w =>
          (ev.getD w false).toNat).sum = m
    from this (2 * off) hneg
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hm m (Nat.lt_succ_self m)]
    have hih := ih fun idx hidx => hm idx (hidx.trans (Nat.lt_succ_self m))
    cases ev.getD (base + 2 * m) false <;>
      simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at hih ⊢ <;>
      omega

private theorem totalFanIn_eq_sum_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.totalFanIn = (c.code.1.map fun g => σ.Arity g.1).sum := by
  unfold Circuit.totalFanIn; rw [Program.cost_eq_sum]
  change (∑ i : Fin c.size, σ.Arity (c.program.lines i).op) =
    (c.program.code.map fun g => σ.Arity g.1).sum
  rw [Program.code_eq_ofFn_lines, List.map_ofFn, List.sum_ofFn]; rfl

private theorem length_hofEmitGateBundle (ℓ B tCur tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    (hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws).length =
      4 * (tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2) := by
  unfold hofEmitGateBundle
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range, length_hofPrimePool]
  ring

private theorem hofEmitSignedGate_props {n s K B E ℓ tPrev errMargin accLen : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {ws : List ℕ} {weights : List ℤ} {θ : ℤ} {ev orig : List Bool}
    (hws_len : ws.length = weights.length)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      let ex := exactTab.getD u (0, 0)
      ex.fst < n + accLen ∧ ex.snd < n + accLen ∧
      ev.getD ex.fst false = orig.getD u false ∧ ev.getD ex.snd false = !orig.getD u false)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      let b := bundleTab.getD u (0, 0)
      b.fst + 4 * b.snd ≤ n + accLen ∧
      (∀ idx < 2 * b.snd, ev.getD (b.fst + 2 * idx + 1) false = !ev.getD (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          (ev.getD (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * (orig.getD u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * (orig.getD u false).toNat + E) ∧
      b.snd ≤ tPrev * hofShiftCount K B * (K + 1) ^ 2) :
    let g := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws weights θ
    g.2.length = Threshold.signature.Arity g.1 ∧
    (∀ w ∈ g.2, w < n + accLen) ∧
    Threshold.thresholdCost g.1 = 1 ∧
    (∀ pMax : ℕ, (∀ α ∈ weights, α.natAbs ≤ pMax) →
      g.2.length ≤ ws.length * pMax *
        max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
    (∀ W : ℕ, (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0 ∨
        (2 ≤ ℓ ∧ errMargin = W * E ∧ 2 * W * E + 1 ≤ tPrev ∧
          (weights.map Int.natAbs).sum ≤ W)) →
      Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false)) =
        decide (θ ≤ ∑ i : Fin ws.length,
          weights.getD i.val 0 * ((orig.getD (ws.getD i.val 0) false).toNat : ℤ))) := by
  dsimp only [hofEmitSignedGate]
  set pairs := ws.zip weights
  let wireOf (p : ℕ × ℤ) : List ℕ :=
    if 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1 then
      let b := bundleTab.getD p.fst (0, 0)
      (List.replicate p.snd.natAbs (if 0 ≤ p.snd then (List.range (2 * b.snd)).map (b.fst + 2 * ·)
        else (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)).flatten
    else
      let ex := exactTab.getD p.fst (0, 0)
      if 0 ≤ (tPrev : ℤ) * p.snd then List.replicate ((tPrev : ℤ) * p.snd).natAbs ex.fst
      else List.replicate ((tPrev : ℤ) * p.snd).natAbs ex.snd
  let adjOf (p : ℕ × ℤ) : ℤ :=
    if 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1 then
      ((p.snd.natAbs * (bundleTab.getD p.fst (0, 0)).snd : ℕ) : ℤ)
    else if 0 ≤ (tPrev : ℤ) * p.snd then 0 else (((tPrev : ℤ) * p.snd).natAbs : ℤ)
  set allWires : List ℕ := pairs.flatMap wireOf
  have hex_mem (p : ℕ × ℤ) (hp : p ∈ pairs) (hnot : ¬ (2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1)) :=
    hexact p.fst (hws_lt p.fst (List.of_mem_zip hp).1)
      (by have := hws_depth p.fst (List.of_mem_zip hp).1; omega)
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · intro w hw
    obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.mp hw
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · simp only [wireOf, hbun, and_self, ↓reduceIte, List.mem_flatten, List.mem_replicate] at hw'
      obtain ⟨_, ⟨_, rfl⟩, hwl⟩ := hw'
      have hbu := (hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2).1
      split_ifs at hwl <;>
        (obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hwl; have := List.mem_range.mp hidx; omega)
    · have hex := hex_mem p hp hbun
      simp only [wireOf, hbun, ↓reduceIte] at hw'
      split_ifs at hw' <;> (rw [(List.mem_replicate.mp hw').2]; first | exact hex.1 | exact hex.2.1)
  · intro pMax hpMax
    rw [show allWires.length = (pairs.map fun p => (wireOf p).length).sum from List.length_flatMap]
    refine (List.sum_le_sum
      (g := fun _ => pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2))
      fun p hp => ?_).trans_eq (by simp [pairs, hws_len, List.map_const', mul_assoc])
    have hα := hpMax p.snd (List.of_mem_zip hp).2
    dsimp only [wireOf]
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · have hbu := (hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2).2.2.2
      simp only [hbun, and_self, ↓reduceIte]
      split_ifs <;>
      · rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          List.length_map, List.length_range]
        exact Nat.mul_le_mul hα ((by nlinarith : 2 * (bundleTab.getD p.fst (0, 0)).snd ≤
          2 * tPrev * hofShiftCount K B * (K + 1) ^ 2).trans (le_max_right _ _))
    · simp only [hbun, ↓reduceIte]
      split_ifs <;>
      · rw [List.length_replicate, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul hα (le_max_left _ _)
  · intro W hW_cases
    rw [eval_threshold_rawGate,
      decide_cutoff_eq allWires.length _ (sum_map_toNat_le_length ev allWires)]
    let sigVal (u : ℕ) : ℤ :=
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := bundleTab.getD u (0, 0)
        (((List.range (2 * b.snd)).map fun idx =>
            (ev.getD (b.fst + 2 * idx) false).toNat).sum : ℤ) - (b.snd : ℤ)
      else (tPrev : ℤ) * ((orig.getD u false).toNat : ℤ)
    have hterm_eq (p : ℕ × ℤ) (hp : p ∈ pairs) :
        (((wireOf p).map fun w => (ev.getD w false).toNat).sum : ℤ) - adjOf p =
          p.snd * sigVal p.fst := by
      by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
      · have hbu := hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2
        simp only [wireOf, adjOf, sigVal, hbun, and_self, ↓reduceIte]
        by_cases hα : 0 ≤ p.snd
        · simp only [hα, ↓reduceIte, List.map_flatten, List.sum_flatten, List.map_replicate,
            List.sum_replicate, smul_eq_mul, Nat.cast_mul, List.map_map, Function.comp_def,
            Int.natAbs_of_nonneg hα]
          ring
        · have hnegSum := sum_map_toNat_neg_pair ev _ _ hbu.2.1
          simp only [hα, ↓reduceIte, List.map_flatten, List.sum_flatten, List.map_replicate,
            List.sum_replicate, smul_eq_mul, Nat.cast_mul,
            Int.ofNat_natAbs_of_nonpos (le_of_not_ge hα),
            List.map_map, Function.comp_def] at hnegSum ⊢
          have hnegZ : ((((List.range (2 * (bundleTab.getD p.fst (0, 0)).snd)).map fun idx =>
                (ev.getD ((bundleTab.getD p.fst (0, 0)).fst + 2 * idx + 1) false).toNat).sum : ℤ)) =
              2 * ((bundleTab.getD p.fst (0, 0)).snd : ℤ) -
                ((((List.range (2 * (bundleTab.getD p.fst (0, 0)).snd)).map fun idx =>
                  (ev.getD ((bundleTab.getD p.fst (0, 0)).fst + 2 * idx) false).toNat).sum :
                    ℤ)) := by
            omega
          rw [hnegZ]
          ring
      · have hex := hex_mem p hp hbun
        simp only [wireOf, adjOf, sigVal, hbun, ↓reduceIte]
        by_cases hw : 0 ≤ (tPrev : ℤ) * p.snd
        · simp only [hw, ↓reduceIte, List.map_replicate, List.sum_replicate, smul_eq_mul, sub_zero,
            Nat.cast_mul, hex.2.2.1, Int.natAbs_of_nonneg hw]
          ring
        · simp only [hw, ↓reduceIte, List.map_replicate, List.sum_replicate, smul_eq_mul,
            Nat.cast_mul, hex.2.2.2, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hw)]
          cases orig.getD p.fst false <;> simp
          ring
    have htotal :
        ((allWires.map fun w => (ev.getD w false).toNat).sum : ℤ) - (pairs.map adjOf).sum =
        ∑ i : Fin ws.length, weights.getD i.val 0 * sigVal (ws.getD i.val 0) := by
      have hp_len : pairs.length = ws.length := by simp [pairs, hws_len]
      have hmap_sum (f : ℕ × ℤ → ℤ) :
          (pairs.map f).sum = ∑ i : Fin ws.length, f (ws.getD i.val 0, weights.getD i.val 0) := by
        rw [← List.sum_ofFn]
        exact congrArg List.sum (List.ext_getElem (by simp [hp_len]) fun i _ h₂ => by
          have hi : i < ws.length := by simpa using h₂
          simp [pairs, List.getD_eq_getElem?_getD, hws_len ▸ hi])
      dsimp only [allWires]
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Nat.cast_list_sum,
        List.map_map, hmap_sum, hmap_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hterm_eq _ (by
        have hi : i.val < pairs.length := by omega
        have hiw : i.val < weights.length := by omega
        simpa [pairs, List.getD_eq_getElem?_getD, hiw] using List.getElem_mem hi)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      show ((tPrev : ℤ) * θ - (errMargin : ℤ) + (pairs.map adjOf).sum ≤
          ((allWires.map fun w => (ev.getD w false).toNat).sum : ℤ)) ↔
        ((tPrev : ℤ) * θ - (errMargin : ℤ) ≤
          ∑ i : Fin ws.length, weights.getD i.val 0 * sigVal (ws.getD i.val 0)) by
        rw [← htotal]
        omega]
    rcases hW_cases with ⟨rfl, rfl, rfl⟩ | ⟨hℓ2, rfl, htPrev, hWsum⟩
    · simp [sigVal]
    · refine signed_perturbation_threshold_iff (k := ws.length) (t := tPrev) (W := W) (E := E)
        (α := fun i => weights.getD i.val 0) (θ := θ)
        (y := fun i => orig.getD (ws.getD i.val 0) false) (z := fun i => sigVal (ws.getD i.val 0))
        (perturbed := fun i => decide (2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1))
        htPrev ?_ fun i => ?_
      · refine (Finset.sum_le_sum (g := fun i : Fin ws.length => (weights.getD i.val 0).natAbs)
          fun _ _ => by split_ifs <;> omega).trans ?_
        rw [← List.sum_ofFn,
          show (List.ofFn fun i : Fin ws.length => (weights.getD i.val 0).natAbs) =
          weights.map Int.natAbs from List.ext_getElem (by simp [hws_len]) fun i _ h₂ => by
            simp [List.getD_eq_getElem?_getD, show i < weights.length by simpa using h₂]]
        exact hWsum
      · have hu_mem : ws.getD i.val 0 ∈ ws := by simp [List.getD_eq_getElem?_getD, i.isLt]
        by_cases hp : 2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1
        · have hbu := (hbundle (ws.getD i.val 0) (hws_lt _ hu_mem) hp.1 hp.2).2.2.1
          simp only [↓reduceIte, sigVal, hp, and_self]
          exact ⟨by omega, by omega⟩
        · dsimp only [sigVal]
          rw [decide_eq_false hp]
          simp only [Bool.false_eq_true, ↓reduceIte, hp]

private theorem flatMap_four_eq_flatten_map {α β γ δ ε : Type*}
    (l1 : List α) (l2 : List β) (l3 : List γ) (l4 : List δ)
    (f : α → β → γ → δ → List ε) :
    (l1.flatMap fun a => l2.flatMap fun b => l3.flatMap fun c => l4.flatMap fun d => f a b c d) =
      ((l1.flatMap fun a => l2.flatMap fun b => l3.flatMap fun c => l4.map fun d =>
        (a, b, c, d)).map fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2).flatten := by
  rw [← List.flatMap_def]; simp only [List.flatMap_assoc, List.flatMap_map]

private theorem chunk4_neg_pair {α : Type*} (d : α) (evalG : α → Bool) (L : List (List α))
    (hL : ∀ ch ∈ L, ∃ g0 g1 g2 g3, ch = [g0, g1, g2, g3] ∧
      evalG g1 = !evalG g0 ∧ evalG g3 = !evalG g2) :
    ∀ idx < L.flatten.length / 2,
      evalG (L.flatten.getD (2 * idx + 1) d) = !evalG (L.flatten.getD (2 * idx) d) := by
  induction L with
  | nil => intro _ h; simp at h
  | cons ch rest ih =>
    obtain ⟨g0, g1, g2, g3, rfl, h10, h32⟩ := hL ch (List.mem_cons_self ..)
    intro idx hidx
    match idx with
    | 0 => exact h10
    | 1 => exact h32
    | idx + 2 =>
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.length_cons] at hidx ⊢
      rw [show 2 * (idx + 2) + 1 = (2 * idx + 1) + 4 by omega,
        show 2 * (idx + 2) = 2 * idx + 4 by omega]
      exact ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) idx (by omega)

private theorem chunk4_even_sum {α β : Type*} (d : α) (evalA : α → Bool) (evalB : β → Bool)
    (L : List (List α)) (M : List (List β)) (hLM : L.length = M.length)
    (hpair : ∀ i (hi : i < L.length), ∃ g0 g1 g2 g3 a0 a1,
      L[i] = [g0, g1, g2, g3] ∧ M[i]'(by omega) = [a0, a1] ∧
      evalA g0 = evalB a0 ∧ evalA g2 = evalB a1) :
    ((List.range (L.flatten.length / 2)).map fun idx =>
        (evalA (L.flatten.getD (2 * idx) d)).toNat).sum =
      (M.flatten.map fun g => (evalB g).toNat).sum := by
  have hrange_shift (m : ℕ) (f : ℕ → ℕ) :
      ((List.range (2 + m)).map f).sum =
        f 0 + f 1 + ((List.range m).map fun i => f (i + 2)).sum := by
    induction m with
    | zero => simp [List.range_succ]
    | succ m' ihm =>
      rw [show 2 + (m' + 1) = (2 + m') + 1 by omega, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, ihm, List.range_succ,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        show 2 + m' = m' + 2 by omega]
      omega
  induction L generalizing M with
  | nil => cases M with | nil => simp | cons _ _ => simp at hLM
  | cons ch rest ih =>
    cases M with
    | nil => simp at hLM
    | cons mch mrest =>
      obtain ⟨g0, g1, g2, g3, a0, a1, hch, hmch, h0, h2⟩ := hpair 0 (by simp)
      simp only [List.getElem_cons_zero] at hch hmch; subst hch; subst hmch
      have hih := ih mrest (by simpa using hLM) fun i hi => by
        obtain ⟨g0', g1', g2', g3', a0', a1', h1, h2', h3, h4⟩ := hpair (i + 1) (by simpa using hi)
        exact ⟨g0', g1', g2', g3', a0', a1', h1, h2', h3, h4⟩
      have hdiv : ([g0, g1, g2, g3] :: rest).flatten.length / 2 = 2 + rest.flatten.length / 2 := by
        simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]; omega
      rw [hdiv, hrange_shift, show ((List.range (rest.flatten.length / 2)).map fun i =>
          (evalA (([g0, g1, g2, g3] :: rest).flatten.getD (2 * (i + 2)) d)).toNat).sum =
        ((List.range (rest.flatten.length / 2)).map fun idx =>
          (evalA (rest.flatten.getD (2 * idx) d)).toNat).sum by congr 1, hih]
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.map_cons,
        List.sum_cons, mul_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, h0, h2]
      omega

private theorem hofEmitGateBundle_props {n s K B E ℓ tCur tPrev errMargin accLen : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {op : IntThreshold.Op} {ws : List ℕ} {ev orig : List Bool}
    (hws_len : ws.length = op.arity) (hop_K : op.arity ≤ K)
    (hop_B : intThresholdBitWidth op ≤ B) (hop_E : hofCollisionBound op.arity B ≤ E)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      let ex := exactTab.getD u (0, 0)
      ex.fst < n + accLen ∧ ex.snd < n + accLen ∧
      ev.getD ex.fst false = orig.getD u false ∧ ev.getD ex.snd false = !orig.getD u false)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      let b := bundleTab.getD u (0, 0)
      b.fst + 4 * b.snd ≤ n + accLen ∧
      (∀ idx < 2 * b.snd, ev.getD (b.fst + 2 * idx + 1) false = !ev.getD (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          (ev.getD (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * (orig.getD u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * (orig.getD u false).toNat + E) ∧
      b.snd ≤ tPrev * hofShiftCount K B * (K + 1) ^ 2)
    (hW_cond : (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
      (2 ≤ ℓ ∧ errMargin = K * hofChebyshevBound (hofPrimeFloor K + tCur) * E ∧
        2 * (K * hofChebyshevBound (hofPrimeFloor K + tCur)) * E + 1 ≤ tPrev)) :
    let blk := hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws
    let off := tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2
    let pMax := hofChebyshevBound (hofPrimeFloor K + tCur)
    let x : BitString op.arity := fun a => orig.getD (ws.getD a.val 0) false
    blk.length = 4 * off ∧
    (∀ g ∈ blk, g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + accLen) ∧ Threshold.thresholdCost g.1 = 1 ∧
      g.2.length ≤ K * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
    (let evalG (g : Threshold.Op × List ℕ) : Bool :=
        Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false))
     (∀ idx, idx < 2 * off →
       evalG (blk.getD (2 * idx + 1) (.not, [])) = !evalG (blk.getD (2 * idx) (.not, []))) ∧
     (let rawSum := ((List.range (2 * off)).map fun idx =>
         (evalG (blk.getD (2 * idx) (.not, []))).toNat).sum
      off + tCur * (IntThreshold.interpretation op x).toNat ≤ rawSum ∧
      rawSum ≤ off + tCur * (IntThreshold.interpretation op x).toNat + E)) := by
  set k := op.arity
  set J := hofShiftCount k B
  set P := hofPrimePool k tCur
  set off := tCur * J * (k + 1) ^ 2
  set pMax := hofChebyshevBound (hofPrimeFloor K + tCur)
  let x : BitString op.arity := fun a => orig.getD (ws.getD a.val 0) false
  let evalG (g : Threshold.Op × List ℕ) : Bool :=
    Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false))
  let cw := List.ofFn fun i : Fin op.arity => hofCoeffW op.arity (op.weight i)
  let posW (p j : ℕ) : List ℤ := cw.map fun c => ((hofMixedCoeff op.arity c j % (p : ℤ)).toNat : ℤ)
  let negW (p j : ℕ) : List ℤ := (posW p j).map fun r => -r
  let mkG (wL : List ℤ) (θ : ℤ) :=
    hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws wL θ
  have hlen := length_hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws
  have hdual (wL : List ℤ) (θ : ℤ) (hlenW : wL.length = op.arity)
      (hmemW : ∀ α ∈ wL, α.natAbs ≤ pMax) (hsumW : (wL.map Int.natAbs).sum ≤ K * pMax) :
      let nwL := wL.map fun r => -r
      (∀ g ∈ [mkG wL θ, mkG nwL (1 - θ)], g.2.length = Threshold.signature.Arity g.1 ∧
        (∀ w ∈ g.2, w < n + accLen) ∧ Threshold.thresholdCost g.1 = 1 ∧
        g.2.length ≤ K * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
      evalG (mkG wL θ) = decide (θ ≤ ∑ i : Fin op.arity, wL.getD i.val 0 * ((x i).toNat : ℤ)) ∧
      evalG (mkG nwL (1 - θ)) = !evalG (mkG wL θ) := by
    have hgate (uL : List ℤ) (t : ℤ) (hlu : uL.length = op.arity)
        (hmu : ∀ α ∈ uL, α.natAbs ≤ pMax) (hsu : (uL.map Int.natAbs).sum ≤ K * pMax) :
        ((mkG uL t).2.length = Threshold.signature.Arity (mkG uL t).1 ∧
          (∀ w ∈ (mkG uL t).2, w < n + accLen) ∧ Threshold.thresholdCost (mkG uL t).1 = 1 ∧
          (mkG uL t).2.length ≤
            K * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
        evalG (mkG uL t) =
          decide (t ≤ ∑ i : Fin op.arity, uL.getD i.val 0 * ((x i).toNat : ℤ)) := by
      have hg := hofEmitSignedGate_props (K := K) (B := B) (E := E) (errMargin := errMargin)
        (θ := t) (hws_len.trans hlu.symm) hws_lt hws_depth hexact hbundle
      refine ⟨⟨hg.1, hg.2.1, hg.2.2.1, (hg.2.2.2.1 pMax hmu).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hws_len ▸ hop_K)))⟩, ?_⟩
      dsimp only [evalG, mkG]
      rw [hg.2.2.2.2 (K * pMax) (hW_cond.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, hsu⟩)]
      congr 2
      exact Finset.sum_equiv (Fin.castOrderIso hws_len).toEquiv (fun _ => by simp) fun _ _ => rfl
    have hg0 := hgate wL θ hlenW hmemW hsumW
    have hg1 := hgate (wL.map (-·)) (1 - θ) (by simp [hlenW])
      (fun α hα => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα; simpa using hmemW r hr)
      (by simpa [List.map_map, Function.comp_def] using hsumW)
    have hnegSum : (∑ i : Fin op.arity, (wL.map (-·)).getD i.val 0 * ((x i).toNat : ℤ)) =
        -(∑ i : Fin op.arity, wL.getD i.val 0 * ((x i).toNat : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        have hiw : i.val < wL.length := by omega
        simp [List.getD_eq_getElem?_getD, hiw]
    refine ⟨fun g hg => (by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hg0.1
        · rw [List.mem_singleton.mp hg]
          exact hg1.1),
      hg0.2, ?_⟩
    rw [hg1.2, hg0.2, hnegSum, Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  have hquad (p : ℕ) (hp : p ∈ P) (j idx q : ℕ) :
      let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat
      let θPos : ℤ := ((q * p + hofIntervalLo op.arity (idx + 1) : ℕ) : ℤ) - (r0 : ℤ)
      let θNeg : ℤ := (r0 : ℤ) - ((q * p + hofIntervalHi op.arity (idx + 1) : ℕ) : ℤ)
      let rw : Fin op.arity → ℕ := fun i =>
        (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (p : ℤ)).toNat
      (∀ g ∈ [mkG (posW p j) θPos, mkG (negW p j) (1 - θPos),
          mkG (negW p j) θNeg, mkG (posW p j) (1 - θNeg)],
        g.2.length = Threshold.signature.Arity g.1 ∧ (∀ w ∈ g.2, w < n + accLen) ∧
        Threshold.thresholdCost g.1 = 1 ∧
        g.2.length ≤ K * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
      evalG (mkG (posW p j) θPos) = intLtfEval (fun i => (rw i : ℤ))
        (Int.ofNat (q * p + hofIntervalLo op.arity (idx + 1)) - Int.ofNat r0) x ∧
      evalG (mkG (negW p j) (1 - θPos)) = !evalG (mkG (posW p j) θPos) ∧
      evalG (mkG (negW p j) θNeg) = intLtfEval (fun i => -((rw i : ℤ)))
        (Int.ofNat r0 - Int.ofNat (q * p + hofIntervalHi op.arity (idx + 1))) x ∧
      evalG (mkG (posW p j) (1 - θNeg)) = !evalG (mkG (negW p j) θNeg) := by
    obtain ⟨hpr, _, hpU⟩ := mem_hofPrimePool_spec hp
    have hp_le : p ≤ pMax :=
      hpU.trans (hofChebyshevBound_mono (Nat.add_le_add_right (hofPrimeFloor_mono hop_K) tCur))
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hpr.pos
    have hpmem : ∀ α ∈ posW p j, α.natAbs ≤ pMax := fun α hα => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hα
      have := Int.emod_lt_of_pos (hofMixedCoeff op.arity c j) hpZ_pos
      have := Int.emod_nonneg (hofMixedCoeff op.arity c j) hpZ_pos.ne'
      simp only [Int.natAbs_natCast]; omega
    have hpsum : ((posW p j).map Int.natAbs).sum ≤ K * pMax :=
      (List.sum_le_sum hpmem).trans (by
        rw [List.map_const', List.sum_replicate, smul_eq_mul,
          show (posW p j).length = op.arity by simp [posW, cw]]
        exact Nat.mul_le_mul_right pMax hop_K)
    have hneg_neg : (negW p j).map (-·) = posW p j := by simp [negW, List.map_map]
    have hdP := hdual (posW p j) (((q * p + hofIntervalLo op.arity (idx + 1) : ℕ) : ℤ) -
      ((hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat : ℤ))
      (by simp [posW, cw]) hpmem hpsum
    have hdN := hdual (negW p j)
      (((hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat : ℤ) -
        ((q * p + hofIntervalHi op.arity (idx + 1) : ℕ) : ℤ)) (by simp [negW, posW, cw])
      (fun α hα => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα; simpa using hpmem r hr)
      (by simpa [negW, List.map_map, Function.comp_def] using hpsum)
    rw [hneg_neg] at hdN
    refine ⟨fun g hg => (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact hdP.1 _ (by simp)
        · exact hdP.1 _ (by simp [negW])
        · exact hdN.1 _ (by simp)
        · exact hdN.1 _ (by simp)), ?_, hdP.2.2, ?_, hdN.2.2⟩
    · rw [hdP.2.1]
      unfold intLtfEval
      simp [posW, cw, List.getD_eq_getElem?_getD]
    · rw [hdN.2.1]
      unfold intLtfEval
      simp [negW, posW, cw, List.getD_eq_getElem?_getD]
  let allParams : List (ℕ × ℕ × ℕ × ℕ) :=
    P.flatMap fun p => (List.range J).flatMap fun j =>
      (List.range (k + 1)).flatMap fun idx => (List.range (k + 1)).map fun q => (p, j, idx, q)
  let mkQ : ℕ × ℕ × ℕ × ℕ → List (Threshold.Op × List ℕ) := fun ⟨pr, j, idx, q⟩ =>
    let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (pr : ℤ)).toNat
    let θPos : ℤ := ((q * pr + hofIntervalLo op.arity (idx + 1) : ℕ) : ℤ) - (r0 : ℤ)
    let θNeg : ℤ := (r0 : ℤ) - ((q * pr + hofIntervalHi op.arity (idx + 1) : ℕ) : ℤ)
    [mkG (posW pr j) θPos, mkG (negW pr j) (1 - θPos),
      mkG (negW pr j) θNeg, mkG (posW pr j) (1 - θNeg)]
  let mkA : ℕ × ℕ × ℕ × ℕ → List (HofAtomicGate op.arity) := fun ⟨pr, j, idx, q⟩ =>
    let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (pr : ℤ)).toNat
    let rw : Fin op.arity → ℕ := fun i =>
      (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (pr : ℤ)).toNat
    [⟨fun i => (rw i : ℤ), Int.ofNat (q * pr + hofIntervalLo op.arity (idx + 1)) - Int.ofNat r0⟩,
     ⟨fun i => -((rw i : ℤ)), Int.ofNat r0 - Int.ofNat (q * pr + hofIntervalHi op.arity (idx + 1))⟩]
  have hflatQ : hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws =
      (allParams.map mkQ).flatten := by
    unfold hofEmitGateBundle
    exact flatMap_four_eq_flatten_map P _ _ _ fun pr j idx q => mkQ (pr, j, idx, q)
  have hflatA : (hofAtomicBundle op B tCur).gates = (allParams.map mkA).flatten := by
    unfold hofAtomicBundle hofBlockGates
    exact flatMap_four_eq_flatten_map P _ _ _ fun pr j idx q => mkA (pr, j, idx, q)
  refine ⟨hlen, fun g hg => ?_, fun idx hidx => ?_, ?_⟩
  · unfold hofEmitGateBundle at hg
    simp only [List.mem_flatMap, List.mem_range] at hg
    obtain ⟨p, hp, j, _, idx, _, q, _, hmem⟩ := hg
    exact (hquad p hp j idx q).1 g hmem
  · rw [hflatQ]
    refine chunk4_neg_pair (.not, []) evalG (allParams.map mkQ) (fun ch hch => ?_) idx
      (by rw [← hflatQ, hlen]; dsimp only [off, J, k] at hidx ⊢; omega)
    obtain ⟨param, hparam, rfl⟩ := List.mem_map.mp hch
    simp only [allParams, List.mem_flatMap, List.mem_map, List.mem_range] at hparam
    obtain ⟨pr, hpr, j, _, idx', _, q, _, rfl⟩ := hparam
    obtain ⟨_, _, h10, _, h32⟩ := hquad pr hpr j idx' q
    exact ⟨_, _, _, _, rfl, h10, h32⟩
  · have hsum_eq : ((List.range (2 * off)).map fun idx =>
        (evalG ((hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws).getD
          (2 * idx) (.not, []))).toNat).sum =
        ((hofAtomicBundle op B tCur).gates.map fun g => (g.eval x).toNat).sum := by
      rw [show 2 * off = (allParams.map mkQ).flatten.length / 2 by
          rw [← hflatQ, hlen]; dsimp only [off, J, k]; omega,
        hflatQ, hflatA]
      refine chunk4_even_sum (.not, []) evalG (fun g => g.eval x) (allParams.map mkQ)
        (allParams.map mkA) (by simp) fun i hi => ?_
      have hmemP : allParams[i]'(by simpa using hi) ∈ allParams := List.getElem_mem _
      simp only [allParams, List.mem_flatMap, List.mem_map, List.mem_range] at hmemP
      obtain ⟨pr, hpr, j, _, idx', _, q, _, hpeq⟩ := hmemP
      obtain ⟨_, h0, _, h2, _⟩ := hquad pr hpr j idx' q
      let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (pr : ℤ)).toNat
      let θPos : ℤ := ((q * pr + hofIntervalLo op.arity (idx' + 1) : ℕ) : ℤ) - (r0 : ℤ)
      let θNeg : ℤ := (r0 : ℤ) - ((q * pr + hofIntervalHi op.arity (idx' + 1) : ℕ) : ℤ)
      let rw_f : Fin op.arity → ℕ := fun a =>
        (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight a)) j % (pr : ℤ)).toNat
      exact ⟨mkG (posW pr j) θPos, mkG (negW pr j) (1 - θPos),
        mkG (negW pr j) θNeg, mkG (posW pr j) (1 - θNeg),
        ⟨fun a => (rw_f a : ℤ),
          Int.ofNat (q * pr + hofIntervalLo op.arity (idx' + 1)) - Int.ofNat r0⟩,
        ⟨fun a => -((rw_f a : ℤ)),
          Int.ofNat r0 - Int.ofNat (q * pr + hofIntervalHi op.arity (idx' + 1))⟩,
        by rw [List.getElem_map, ← hpeq], by rw [List.getElem_map, ← hpeq], h0, h2⟩
    rw [hsum_eq]
    obtain ⟨hlo, hhi⟩ := hitCount_hofAtomicBundle_bounds op hop_B tCur x
    exact ⟨hlo, hhi.trans (Nat.add_le_add_left hop_E _)⟩

/-! ### 3. Layer-by-layer compilation invariant and circuit theorems -/

private abbrev hofDT {n : ℕ} (C : Circuit IntThreshold.signature n 1) : List ℕ :=
  Circuit.rawDepthTable (σ := IntThreshold.signature) n C.code.1

private abbrev hofB {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxBitWidth C.code.1

private abbrev hofK {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxFanIn C.code.1

private abbrev hofE {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxCollision (hofB C) C.code.1

private abbrev hofSt (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    HofLayerState :=
  hofEmitLayers d n (hofK C) (hofB C) (hofE C) C.code.1 (hofDT C) m

private abbrev hofSLe {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 ≤ m)

private abbrev hofSCol {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 ≤ m)

private structure HofLayerInv (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : Prop where
  wf : Program.IsCodeFrom Threshold.signature n 0 (hofSt d C m).accGates
  tdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) Threshold.thresholdCost) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m
  rdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) 1) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m + 1
  exactLen : (hofSt d C m).exactTab.length = n + C.code.1.length
  bundleLen : (hofSt d C m).bundleTab.length = n + C.code.1.length
  exactOk : ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m)) →
      ((hofSt d C m).exactTab.getD u (0, 0)).fst < n + (hofSt d C m).accGates.length ∧
      ((hofSt d C m).exactTab.getD u (0, 0)).snd < n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false
  bundleOk : ∀ g (hg : g < C.code.1.length), 1 ≤ m → (hofDT C).getD (n + g) 0 = m →
      ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - m) *
          hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2 ∧
      ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst +
          4 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤
        n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - m) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat ≤
          ((List.range (2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false).toNat).sum ≤
          ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - m) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat + hofE C)
  sizeOk : (hofSt d C m).accGates.length ≤
      n + hofSCol C m * 2 +
        hofSLe C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2)
  wireOk : ((hofSt d C m).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) +
        hofSLe C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 *
          max 1 (2 * hofK C *
            hofChebyshevBound (hofPrimeFloor (hofK C) + hofLayerPrecision (hofK C) (hofE C) d) *
            hofLayerPrecision (hofK C) (hofE C) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2))

private theorem countP_add_eq {α : Type*} (l : List α) (p q r : α → Bool)
    (h : ∀ a ∈ l, (r a).toNat = (p a).toNat + (q a).toNat) :
    l.countP r = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons]
    have ha := h a (List.mem_cons_self ..)
    have hrest := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp [hp, hq, hr] at ha ⊢ <;> omega

private theorem hofEmitLayers_inv_zero (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    HofLayerInv d C 0 := by
  let initNot : List (Threshold.Op × List ℕ) := (List.range n).map fun i => (.not, [i])
  have hnot_wf : Program.IsCodeFrom Threshold.signature n 0 initNot :=
    Program.isCodeFrom_of_forall fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
      exact ⟨rfl, fun w hw => by rw [List.mem_singleton.mp hw]; omega⟩
  have hnot_layer {α : Type} (l : List α) (hl : l.length = n) :
      ∀ g ∈ initNot, ∀ w ∈ g.2, w < l.length := fun g hg w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [hl, List.mem_singleton.mp hw]
    exact List.mem_range.mp hi
  refine ⟨hnot_wf, ?_, ?_, by simp [hofSt, hofEmitLayers], by simp [hofSt, hofEmitLayers],
    ?_, fun _ _ h => by omega, by simp [hofSt, hofEmitLayers]; omega, ?_⟩
  · exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 0)
      Threshold.thresholdCost (List.replicate n 0) initNot (hnot_layer _ (List.length_replicate))
      (fun v hv => by rw [List.eq_of_mem_replicate hv])
      (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact le_rfl)
  · exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 1)
      (1 : Threshold.Op → ℕ) (List.replicate n 0) initNot (hnot_layer _ (List.length_replicate))
      (fun v hv => by rw [List.eq_of_mem_replicate hv]) (fun _ _ => le_rfl)
  · intro u hu hdep
    have hu_in : u < n := by
      by_contra hge
      have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
        (by omega : u - n < C.code.1.length)
      rw [show n + (u - n) = u by omega] at hpos
      dsimp only [hofDT] at hdep
      omega
    have hex_eq : (hofSt d C 0).exactTab.getD u (0, 0) = (u, n + u) := by
      dsimp only [hofSt, hofEmitLayers]
      rw [List.getD_append _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hu_in])]
      simp
    rw [hex_eq]
    refine ⟨by simp [hofSt, hofEmitLayers]; omega,
      by simp [hofSt, hofEmitLayers]; omega, fun x => ?_⟩
    have horig_u :
        (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false =
        x ⟨u, hu_in⟩ := by
      rw [getD_evalCode_of_lt _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      simp [hu_in]
    rw [horig_u]
    constructor
    · rw [getD_evalCode_of_lt _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      simp [hu_in]
    · change (evalCode Threshold.interpretation false (List.ofFn x) initNot).getD (n + u) false = _
      rw [evalCode_layer Threshold.interpretation false (List.ofFn x) initNot
          (hnot_layer _ (List.length_ofFn)),
        List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [initNot, hu_in])]
      simp [initNot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu_in]
  · simp [hofSt, hofEmitLayers, Function.comp_def, Threshold.Op.arity]
    omega

private theorem hofEmitLayer_bundleHyp_at {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (x : BitString n) :
    ∀ u < n + C.code.1.length, 2 ≤ m + 1 → (hofDT C).getD u 0 = m + 1 - 1 →
      let b := (hofSt d C m).bundleTab.getD u (0, 0)
      let tPrev := if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
      b.fst + 4 * b.snd ≤ n + (hofSt d C m).accGates.length ∧
      (∀ idx < 2 * b.snd,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          (b.fst + 2 * idx + 1) false =
          !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
          u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * ((evalCode IntThreshold.interpretation false (List.ofFn x)
          C.code.1).getD u false).toNat + hofE C) ∧
      b.snd ≤ tPrev * hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 := by
  intro u hu hℓ2 hdu
  have hu_ge : n ≤ u := by
    by_contra hlt
    have := Circuit.getD_rawDepthTable_input n C.code.1 (Nat.lt_of_not_ge hlt)
    dsimp only [hofDT] at hdu
    omega
  have hgu : u - n < C.code.1.length := by omega
  have heq : n + (u - n) = u := by omega
  have hb := hprev.bundleOk (u - n) hgu (by omega) (by rw [heq, hdu]; omega)
  have htP : (if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)) =
      hofLayerPrecision (hofK C) (hofE C) (d - m) := ite_eq_right (by omega)
  rw [heq] at hb; dsimp only
  refine ⟨hb.2.1, (hb.2.2 x).1, by rw [htP]; exact (hb.2.2 x).2, ?_⟩
  rw [hb.1, htP]
  have hk_le : C.code.1[u - n].1.arity ≤ hofK C := arity_le_hofRawMaxFanIn (List.getElem_mem hgu)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hofShiftCount_mono hk_le))
    (Nat.pow_le_pow_left (by omega) 2)

private theorem hofEmitLayer_step_W_cond {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hm1 : m + 1 ≤ d) :
    let ℓ := m + 1
    let tCur := hofLayerPrecision (hofK C) (hofE C) (d - ℓ)
    let tPrev := if ℓ = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
    let errMargin := if ℓ = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - ℓ) * hofE C
    (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
      (2 ≤ ℓ ∧ errMargin = hofK C * hofChebyshevBound (hofPrimeFloor (hofK C) + tCur) * hofE C ∧
        2 * (hofK C * hofChebyshevBound (hofPrimeFloor (hofK C) + tCur)) * hofE C + 1 ≤ tPrev) := by
  by_cases h1 : m + 1 = 1
  · exact Or.inl ⟨h1, by simp [h1], by simp [h1]⟩
  · refine Or.inr ⟨by omega, by simp only [h1, ↓reduceIte, hofLayerWeightCap], ?_⟩
    simp only [h1, ↓reduceIte, show d - m = d - (m + 1) + 1 by omega]
    exact hofLayerPrecision_step_ge (hofK C) (hofE C) (d - (m + 1))

private abbrev hofStepCollapseBlocks (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : List (List (Threshold.Op × List ℕ)) :=
  (List.range C.code.1.length).map fun g =>
    if 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1 then
      let b := (hofSt d C m).bundleTab.getD (n + g) (0, 0)
      [(.threshold (2 * b.snd) (b.snd + hofE C + 1),
        (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
       (.threshold (2 * b.snd) (b.snd - hofE C),
        (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)]
    else []

private abbrev hofStepBundleBlocks (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : List (List (Threshold.Op × List ℕ)) :=
  C.code.1.zipIdx.map fun ((op, ws), g) =>
    if (hofDT C).getD (n + g) 0 = m + 1 then
      hofEmitGateBundle (m + 1) (hofB C) (hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)))
        (if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m))
        (if m + 1 = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - (m + 1)) * hofE C)
        (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab op ws
    else []

private abbrev hofMaxGateFanIn (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  let tMax := hofLayerPrecision (hofK C) (hofE C) d
  let pMax := hofChebyshevBound (hofPrimeFloor (hofK C) + tMax)
  max 1 (2 * hofK C * pMax * tMax * hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2)

private theorem hofSt_accGates_succ (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    (hofSt d C (m + 1)).accGates =
      (hofSt d C m).accGates ++
        ((hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten) := by
  simp only [hofSt, hofEmitLayers, hofEmitLayer, hofStepCollapseBlocks, hofStepBundleBlocks,
    List.append_assoc]

private theorem hof_eval_collapsed_pos {bSnd E t : ℕ} {raw : ℕ} {v : Bool}
    (h1 : bSnd + t * v.toNat ≤ raw) (h2 : raw ≤ bSnd + t * v.toNat + E) (ht : E + 1 ≤ t) :
    decide (bSnd + E + 1 ≤ raw) = v := by
  cases v <;> simp at h1 h2 ⊢ <;> omega

private theorem hofEmitLayer_step_col_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    ∀ g ∈ (hofStepCollapseBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧ Threshold.thresholdCost g.1 = 1 := by
  intro gate hgate
  simp only [List.mem_flatten, List.mem_map, List.mem_range] at hgate
  obtain ⟨blk, ⟨idx, hidx, rfl⟩, hmem⟩ := hgate
  by_cases hcond : 2 ≤ m + 1 ∧ (hofDT C).getD (n + idx) 0 = m + 1 - 1
  · simp only [hcond, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hb := (hprev.bundleOk idx hidx (by omega) (by omega)).2.1
    rcases hmem with rfl | rfl <;>
    · refine ⟨by simp, fun w hw => ?_, rfl⟩
      simp only [List.mem_map, List.mem_range] at hw; obtain ⟨j, hj, rfl⟩ := hw; omega
  · simp only [hcond, ↓reduceIte] at hmem; cases hmem

private theorem hofEmitLayer_step_bun_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ g ∈ (hofStepBundleBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧
      Threshold.thresholdCost g.1 = 1 ∧ g.2.length ≤ hofMaxGateFanIn d C := by
  intro gate hgate
  simp only [List.mem_flatten, List.mem_map] at hgate
  obtain ⟨blk, ⟨⟨⟨op, ws⟩, gidx⟩, hentry, rfl⟩, hmem⟩ := hgate
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hentry
  have hj' : j < C.code.1.length := by simpa using hj
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hjeq
  rcases hjeq with ⟨hge, rfl⟩
  by_cases hdep : (hofDT C).getD (n + j) 0 = m + 1
  · simp only [hdep, ↓reduceIte] at hmem
    have hgm : (op, ws) ∈ C.code.1 := hge ▸ List.getElem_mem hj'
    let x0 : BitString n := fun _ => false
    have hprops := hofEmitGateBundle_props (n := n) (s := C.code.1.length)
      (K := hofK C) (B := hofB C) (E := hofE C) (ℓ := m + 1)
      (tCur := hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)))
      (tPrev := if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m))
      (errMargin := if m + 1 = 1 then 0 else
        hofLayerWeightCap (hofK C) (hofE C) (d - (m + 1)) * hofE C)
      (accLen := (hofSt d C m).accGates.length) (depthTab := hofDT C)
      (exactTab := (hofSt d C m).exactTab) (bundleTab := (hofSt d C m).bundleTab)
      (op := op) (ws := ws)
      (ev := evalCode Threshold.interpretation false (List.ofFn x0) (hofSt d C m).accGates)
      (orig := evalCode IntThreshold.interpretation false (List.ofFn x0) C.code.1)
      (by have := (C.isCodeFrom_code.getElem j hj').1; rwa [hge] at this)
      (arity_le_hofRawMaxFanIn hgm) (intThresholdBitWidth_le_hofRawMaxBitWidth hgm)
      (hofCollisionBound_le_hofRawMaxCollision (hofB C) hgm)
      (fun u hu => by have := (C.isCodeFrom_code.getElem j hj').2 u (by rw [hge]; exact hu); omega)
      (fun u hu => by
        have := Circuit.getD_rawDepthTable_wire_lt n C.code.1 hj' (by rw [hge]; exact hu)
          ((C.isCodeFrom_code.getElem j hj').2 u (by rw [hge]; exact hu))
        dsimp only [hofDT] at hdep ⊢
        omega)
      (fun u hu hd => let h := hprev.exactOk u hu (by simpa using hd); ⟨h.1, h.2.1, h.2.2 x0⟩)
      (hofEmitLayer_bundleHyp_at hprev x0) (hofEmitLayer_step_W_cond hm1)
    obtain ⟨har, hwlt, htc, hfan⟩ := hprops.2.1 gate hmem
    refine ⟨har, hwlt, htc, hfan.trans ?_⟩
    set K := hofK C
    set B := hofB C
    set E := hofE C
    set Jmax := hofShiftCount K B
    set tCur := hofLayerPrecision K E (d - (m + 1))
    set tPrev := if m + 1 = 1 then 1 else hofLayerPrecision K E (d - m)
    set tMax := hofLayerPrecision K E d
    have htCur_le : tCur ≤ tMax := hofLayerPrecision_mono (Nat.sub_le d (m + 1))
    have htPrev_le : tPrev ≤ tMax := by
      dsimp only [tPrev]
      split_ifs
      · exact (by omega : 1 ≤ E + 1).trans (hofLayerPrecision_ge K E d)
      · exact hofLayerPrecision_mono (Nat.sub_le d m)
    have hp_le := hofChebyshevBound_mono (Nat.add_le_add_left htCur_le (hofPrimeFloor K))
    have hmax_le : max tPrev (2 * tPrev * Jmax * (K + 1) ^ 2) ≤ 2 * tMax * Jmax * (K + 1) ^ 2 := by
      have hJpos : 1 ≤ Jmax := by
        unfold Jmax hofShiftCount
        omega
      have h2 : 2 * tPrev * Jmax * (K + 1) ^ 2 ≤ 2 * tMax * Jmax * (K + 1) ^ 2 := by gcongr
      have h1 : 1 ≤ 2 * Jmax * (K + 1) ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by omega) hJpos) (Nat.pow_pos (Nat.succ_pos K))
      exact max_le (((Nat.le_mul_of_pos_right tPrev h1).trans_eq (by ring)).trans h2) h2
    calc K * hofChebyshevBound (hofPrimeFloor K + tCur) * max tPrev (2 * tPrev * Jmax * (K + 1) ^ 2)
        ≤ K * hofChebyshevBound (hofPrimeFloor K + tMax) * (2 * tMax * Jmax * (K + 1) ^ 2) := by
          gcongr
      _ = 2 * K * hofChebyshevBound (hofPrimeFloor K + tMax) * tMax * Jmax * (K + 1) ^ 2 := by ring
      _ ≤ hofMaxGateFanIn d C := le_max_right _ _
  · simp only [hdep, ↓reduceIte] at hmem
    cases hmem

private theorem hofEmitLayer_step_gate_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    (∀ g ∈ (hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧
      Threshold.thresholdCost g.1 = 1) ∧
    (∀ g ∈ (hofStepBundleBlocks d C m).flatten, g.2.length ≤ hofMaxGateFanIn d C) := by
  have hcol := hofEmitLayer_step_col_props hprev
  have hbun := hofEmitLayer_step_bun_props hprev hm1
  refine ⟨fun g hg => ?_, fun g hg => (hbun g hg).2.2.2⟩
  rcases List.mem_append.mp hg with h | h
  · exact hcol g h
  · have h' := hbun g h; exact ⟨h'.1, h'.2.1, h'.2.2.1⟩

private theorem evalCode_step_at_offset {d n m : ℕ} {C : Circuit IntThreshold.signature n 1}
    (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) (x : BitString n)
    {off : ℕ} {gate : Threshold.Op × List ℕ}
    (hget : ((hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten)[off]? =
      some gate) :
    let evPrev := evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates
    (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
        (n + (hofSt d C m).accGates.length + off) false =
      Threshold.interpretation gate.1
        (fun a => gate.2[a.val]?.elim false (evPrev.getD · false)) := by
  intro evPrev
  have hev_len : evPrev.length = n + (hofSt d C m).accGates.length := by
    rw [length_evalCode, List.length_ofFn]
  rw [hofSt_accGates_succ, evalCode_append,
    evalCode_layer Threshold.interpretation false evPrev _ fun g hg w hw =>
      hev_len.symm ▸ ((hofEmitLayer_step_gate_props hprev hm1).1 g hg).2.1 w hw,
    List.getD_append_right _ _ _ _ (by rw [hev_len]; omega), hev_len, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, List.getElem?_map, hget]
  rfl

private theorem hofEmitLayers_inv_step_exactOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m + 1)) →
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false := by
  set st := hofSt d C m
  set ℓ := m + 1
  set startCollapse := n + st.accGates.length
  set collapseBlocks := hofStepCollapseBlocks d C m
  set collapseBases := hofPrefixSums startCollapse (collapseBlocks.map List.length)
  have hacc_eq := hofSt_accGates_succ d C m
  have hlen_pre : (st.exactTab.take n).length = n := by
    rw [List.length_take, hprev.exactLen, Nat.min_eq_left (Nat.le_add_right _ _)]
  have hkeepPrev (u' : ℕ) (hu' : u' < n + C.code.1.length)
      (hdep' : (hofDT C).getD u' 0 = 0 ∨ (1 ≤ (hofDT C).getD u' 0 ∧ (hofDT C).getD u' 0 + 1 ≤ m)) :
      (st.exactTab.getD u' (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
      (st.exactTab.getD u' (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          (st.exactTab.getD u' (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u' false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          (st.exactTab.getD u' (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u' false := by
    have hprevU := hprev.exactOk u' hu' hdep'
    have hle_acc : st.accGates.length ≤ (hofSt d C (m + 1)).accGates.length := by
      rw [hacc_eq, List.length_append]
      exact Nat.le_add_right _ _
    refine ⟨lt_of_lt_of_le hprevU.1 (Nat.add_le_add_left hle_acc n),
      lt_of_lt_of_le hprevU.2.1 (Nat.add_le_add_left hle_acc n), fun x => ?_⟩
    have hlen_ev : (evalCode Threshold.interpretation false (List.ofFn x) st.accGates).length =
        n + st.accGates.length := by rw [length_evalCode, List.length_ofFn]
    rw [hacc_eq, evalCode_append,
      getD_evalCode_of_lt (x := evalCode Threshold.interpretation false (List.ofFn x) st.accGates)
        _ _ _ (hlen_ev.symm ▸ hprevU.1),
      getD_evalCode_of_lt (x := evalCode Threshold.interpretation false (List.ofFn x) st.accGates)
        _ _ _ (hlen_ev.symm ▸ hprevU.2.1)]
    exact hprevU.2.2 x
  intro u hu hdep
  by_cases hu_lt_n : u < n
  · rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) = st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hu_lt_n, ← List.getD_eq_getElem?_getD]]
    exact hkeepPrev u hu (Or.inl (Circuit.getD_rawDepthTable_input n C.code.1 hu_lt_n))
  · set g := u - n
    have hg_lt : g < C.code.1.length := by omega
    have hu_eq : n + g = u := by omega
    rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) =
        if 2 ≤ ℓ ∧ (hofDT C).getD u 0 = ℓ - 1 then
          (collapseBases.getD g 0, collapseBases.getD g 0 + 1)
        else st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append_right _ _ _ _ (by omega), hlen_pre, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hg_lt), Option.getD_some]
      simp [g, hu_eq, ℓ, collapseBases, startCollapse, collapseBlocks, st]]
    by_cases hcol : 2 ≤ ℓ ∧ (hofDT C).getD u 0 = ℓ - 1
    · rw [ite_eq_left hcol]
      have hb := hprev.bundleOk g hg_lt (by omega) (hu_eq.symm ▸ hcol.2)
      set b := st.bundleTab.getD u (0, 0)
      set offG := ((collapseBlocks.map List.length).take g).sum
      have hblk_g : collapseBlocks[g]'(by simp [collapseBlocks, hg_lt]) =
          [(.threshold (2 * b.snd) (b.snd + hofE C + 1),
              (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
           (.threshold (2 * b.snd) (b.snd - hofE C),
              (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)] := by
        simp only [collapseBlocks, hofStepCollapseBlocks, List.getElem_map, List.getElem_range,
          hu_eq, hcol, and_self, ↓reduceIte, ℓ, st, b]
      have hbase_eq : collapseBases.getD g 0 = startCollapse + offG :=
        getD_hofPrefixSums startCollapse _ (by simp [collapseBlocks, hg_lt])
      have hget0 := by
        simpa [hblk_g] using getElem?_flatten_block collapseBlocks (i := g) (r := 0)
          (by simp [collapseBlocks, hg_lt]) (by simp [hblk_g])
      have hget1 := by
        simpa [hblk_g] using getElem?_flatten_block collapseBlocks (i := g) (r := 1)
          (by simp [collapseBlocks, hg_lt]) (by simp [hblk_g])
      have hidx1_lt : offG + 1 < collapseBlocks.flatten.length :=
        (List.getElem?_eq_some_iff.mp hget1).1
      have hbase_lt : collapseBases.getD g 0 + 1 < n + (hofSt d C (m + 1)).accGates.length := by
        rw [hacc_eq, List.length_append, List.length_append, hbase_eq]
        dsimp only [startCollapse, collapseBlocks, st, offG] at hidx1_lt ⊢
        omega
      refine ⟨Nat.lt_of_succ_lt hbase_lt, hbase_lt, fun x => ?_⟩
      set evPrev := evalCode Threshold.interpretation false (List.ofFn x) st.accGates
      have htM_ge := hofLayerPrecision_ge (hofK C) (hofE C) (d - m)
      have hbm := hb.2.2 x
      rw [hu_eq] at hb hbm
      have hoff_ge : hofE C + 1 ≤ b.snd := by
        rw [hb.1, mul_assoc]
        exact htM_ge.trans (Nat.le_mul_of_pos_right _
          (Nat.mul_pos (Nat.succ_pos _) (by positivity)))
      have hev0 := evalCode_step_at_offset (off := offG) hprev hm1 x
        (by
          rw [List.getElem?_append_left (Nat.lt_of_succ_lt hidx1_lt)]
          exact hget0)
      have hev1 := evalCode_step_at_offset (off := offG + 1) hprev hm1 x
        (by
          rw [List.getElem?_append_left hidx1_lt]
          exact hget1)
      dsimp only
      rw [hbase_eq, show startCollapse + offG = n + st.accGates.length + offG from rfl,
        show n + st.accGates.length + offG + 1 = n + st.accGates.length + (offG + 1) by omega,
        hev0, hev1]
      constructor
      · have hevP := eval_threshold_rawGate evPrev
          ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx) (b.snd + hofE C + 1)
        rw [show ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx).length = 2 * b.snd by
          simp] at hevP
        rw [hevP, List.map_map]
        exact hof_eval_collapsed_pos hbm.2.1 hbm.2.2 htM_ge
      · have hevN := eval_threshold_rawGate evPrev
          ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1) (b.snd - hofE C)
        have hpairSum := sum_map_toNat_neg_pair evPrev b.fst b.snd hbm.1
        rw [show ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1).length = 2 * b.snd by
          simp] at hevN
        rw [hevN]
        simp only [List.map_map, Function.comp_def] at hpairSum ⊢
        have ⟨h1, h2⟩ := hbm.2
        dsimp only [b, st, evPrev] at hpairSum h1 h2 hoff_ge ⊢
        cases hval :
            (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false <;>
          (rw [hval] at h1 h2
           simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero,
             Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 ⊢
           omega)
    · rw [ite_eq_right hcol]
      exact hkeepPrev u hu (by omega)

private theorem hofEmitLayers_inv_step_bundleOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ g (hg : g < C.code.1.length), 1 ≤ m + 1 → (hofDT C).getD (n + g) 0 = m + 1 →
      ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
          hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2 ∧
      ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst +
          4 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd ≤
        n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
            (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x)
                (hofSt d C (m + 1)).accGates).getD
              (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat ≤
          ((List.range (2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x)
              (hofSt d C (m + 1)).accGates).getD
              (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx)
              false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x)
              (hofSt d C (m + 1)).accGates).getD
              (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx)
              false).toNat).sum ≤
          ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat + hofE C) := by
  set st := hofSt d C m
  set ℓ := m + 1
  set tCur := hofLayerPrecision (hofK C) (hofE C) (d - ℓ)
  set tPrev := if ℓ = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
  set errMargin := if ℓ = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - ℓ) * hofE C
  set collapseFlat := (hofStepCollapseBlocks d C m).flatten
  set startBundle := n + st.accGates.length + collapseFlat.length
  set bundleBlocks := hofStepBundleBlocks d C m
  set bundleBases := hofPrefixSums startBundle (bundleBlocks.map List.length)
  intro g hg _ hdep
  set op := C.code.1[g].1
  set ws := C.code.1[g].2
  set off := tCur * hofShiftCount op.arity (hofB C) * (op.arity + 1) ^ 2
  have hbun_entry :
      (hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0) = (bundleBases.getD g 0, off) := by
    change (List.replicate n (0, 0) ++ _).getD (n + g) (0, 0) = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hg]), Option.getD_some]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hdep, ℓ, ↓reduceIte, off, op]
    rfl
  have hblk_g : bundleBlocks[g]'(by simp [bundleBlocks, hg]) =
      hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
        (hofDT C) st.exactTab st.bundleTab op ws := by
    simp only [bundleBlocks, hofStepBundleBlocks, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add, hdep, ↓reduceIte, ℓ, tCur, tPrev, errMargin, st, op, ws]
  have hblk_len : (bundleBlocks[g]'(by simp [bundleBlocks, hg])).length = 4 * off :=
    hblk_g ▸ length_hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
      (hofDT C) st.exactTab st.bundleTab op ws
  have hbase_eq :
      bundleBases.getD g 0 = startBundle + ((bundleBlocks.map List.length).take g).sum :=
    getD_hofPrefixSums startBundle _ (by simp [bundleBlocks, hg])
  have hbase_bound :
      ((bundleBlocks.map List.length).take g).sum + 4 * off ≤ bundleBlocks.flatten.length := by
    have hsub := List.Sublist.sum_le_sum
      (List.take_sublist (g + 1) (bundleBlocks.map List.length)) (fun _ _ => Nat.zero_le _)
    rw [List.take_succ_eq_append_getElem (by simp [bundleBlocks, hg]), List.sum_append,
      List.sum_singleton] at hsub
    rw [List.length_flatten]
    simpa [hblk_len] using hsub
  rw [hbun_entry]
  refine ⟨rfl, by
      rw [hofSt_accGates_succ, List.length_append, List.length_append, hbase_eq]
      dsimp only [startBundle, collapseFlat, bundleBlocks, st] at *
      omega, fun x => ?_⟩
  have hws_len : ws.length = op.arity := (C.isCodeFrom_code.getElem g hg).1
  have hgm : (op, ws) ∈ C.code.1 := List.getElem_mem hg
  have hprops := hofEmitGateBundle_props hws_len (arity_le_hofRawMaxFanIn hgm)
    (intThresholdBitWidth_le_hofRawMaxBitWidth hgm)
    (hofCollisionBound_le_hofRawMaxCollision (hofB C) hgm)
    (fun u hu => by have := (C.isCodeFrom_code.getElem g hg).2 u hu; omega)
    (fun u hu => by
      have := Circuit.getD_rawDepthTable_wire_lt n C.code.1 hg hu
        ((C.isCodeFrom_code.getElem g hg).2 u hu)
      dsimp only [hofDT] at hdep ⊢
      omega)
    (fun u hu hd => let h := hprev.exactOk u hu (by simpa [ℓ] using hd); ⟨h.1, h.2.1, h.2.2 x⟩)
    (hofEmitLayer_bundleHyp_at hprev x) (hofEmitLayer_step_W_cond hm1)
  have hlookup (r : ℕ) (hr : r < 4 * off) :
      (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
        (bundleBases.getD g 0 + r) false =
      let gate := (hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
        (hofDT C) st.exactTab st.bundleTab op ws).getD r (.not, [])
      Threshold.interpretation gate.1 (fun a => gate.2[a.val]?.elim false
        ((evalCode Threshold.interpretation false (List.ofFn x) st.accGates).getD · false)) := by
    have hget := getElem?_flatten_block bundleBlocks (by simp [bundleBlocks, hg])
      (hblk_len.symm ▸ hr)
    have hstep := evalCode_step_at_offset hprev hm1 x
      (by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hget)
    rw [hbase_eq, show startBundle + ((bundleBlocks.map List.length).take g).sum + r =
      n + st.accGates.length +
        (collapseFlat.length + (((bundleBlocks.map List.length).take g).sum + r)) by
      dsimp only [startBundle]; omega, hstep]
    have hgetr : (hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
        (hofDT C) st.exactTab st.bundleTab op ws).getD r (.not, []) =
        (bundleBlocks[g]'(by simp [bundleBlocks, hg]))[r]'(hblk_len.symm ▸ hr) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [← hblk_g, hblk_len]; exact hr), Option.getD_some]
      simp [hblk_g]
    rw [hgetr]
  have horig_g :
      (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD (n + g) false =
      IntThreshold.interpretation op (fun a =>
        (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
          (ws.getD a.val 0) false) := by
    have hg_ev := getD_evalCode IntThreshold.interpretation false (List.ofFn x)
      ((List.length_ofFn (f := x)).symm ▸ C.isCodeFrom_code) (List.getElem?_eq_getElem hg)
    rw [List.length_ofFn] at hg_ev
    rw [hg_ev]
    dsimp only [op, ws]
    congr 1
    funext a
    have ha : a.val < C.code.1[g].2.length := hws_len.symm ▸ a.isLt
    simp [List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD]
  refine ⟨fun idx hidx => ?_, ?_⟩
  · rw [show bundleBases.getD g 0 + 2 * idx + 1 = bundleBases.getD g 0 + (2 * idx + 1) by omega,
      hlookup (2 * idx + 1) (by omega), hlookup (2 * idx) (by omega)]
    exact hprops.2.2.1 idx hidx
  · rw [List.map_congr_left fun idx hidx => by
        have := List.mem_range.mp hidx
        rw [hlookup (2 * idx) (by omega)],
      horig_g]
    exact hprops.2.2.2

private theorem countP_add_disjoint {α : Type*} (l : List α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hdisj : ∀ a ∈ l, ¬(Q a ∧ R a)) (hiff : ∀ a ∈ l, P a ↔ Q a ∨ R a) :
    l.countP (fun a => decide (P a)) =
      l.countP (fun a => decide (Q a)) + l.countP (fun a => decide (R a)) :=
  countP_add_eq l _ _ _ fun a ha => by
    by_cases hq : Q a <;> by_cases hr : R a
    · exact absurd ⟨hq, hr⟩ (hdisj a ha)
    · rw [decide_eq_true hq, decide_eq_false hr, decide_eq_true ((hiff a ha).mpr (Or.inl hq))]; rfl
    · rw [decide_eq_false hq, decide_eq_true hr, decide_eq_true ((hiff a ha).mpr (Or.inr hr))]; rfl
    · rw [decide_eq_false hq, decide_eq_false hr,
        decide_eq_false (fun hp => ((hiff a ha).mp hp).elim hq hr)]; rfl

private theorem hofEmitLayers_inv_step_bounds {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    (hofSt d C (m + 1)).accGates.length ≤
      n + hofSCol C (m + 1) * 2 +
        hofSLe C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) ∧
    ((hofSt d C (m + 1)).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) +
        hofSLe C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 * hofMaxGateFanIn d C) := by
  have hgp := hofEmitLayer_step_gate_props hprev hm1
  set tCur := hofLayerPrecision (hofK C) (hofE C) (d - (m + 1))
  set Jmax := hofShiftCount (hofK C) (hofB C)
  set tMax := hofLayerPrecision (hofK C) (hofE C) d
  set collapseBlocks := hofStepCollapseBlocks d C m
  set bundleBlocks := hofStepBundleBlocks d C m
  have hsum_ite (l : List ℕ) (p : ℕ → Bool) (c : ℕ) :
      (l.map fun g => if p g then c else 0).sum = l.countP p * c := by
    induction l with
    | nil => simp
    | cons a rest ih => cases hpa : p a <;> simp [hpa, ih, Nat.add_mul, Nat.add_comm]
  have hcol_iff (g : ℕ) :
      (2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1) ↔
        (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1) := by omega
  have hcol_len : collapseBlocks.flatten.length ≤
      ((List.range C.code.1.length).countP fun g =>
        decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)) * 2 := by
    rw [List.length_flatten, ← hsum_ite]
    simp only [collapseBlocks, hofStepCollapseBlocks, List.map_map]
    refine List.sum_le_sum fun g _ => ?_
    dsimp only [Function.comp_apply]
    by_cases h : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1
    · rw [ite_eq_left h, decide_eq_true ((hcol_iff g).mp h)]
      simp
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have hbun_len : bundleBlocks.flatten.length ≤
      ((List.range C.code.1.length).countP fun g => decide ((hofDT C).getD (n + g) 0 = m + 1)) *
        (4 * tMax * Jmax * (hofK C + 1) ^ 2) := by
    rw [List.length_flatten, ← hsum_ite, show bundleBlocks.map List.length =
      (List.range C.code.1.length).map fun g =>
        if h : g < C.code.1.length then if (hofDT C).getD (n + g) 0 = m + 1 then
          4 * (tCur * hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2)
        else 0 else 0
      from List.ext_getElem (by simp [bundleBlocks]) fun i _ hi₂ => by
        have hi : i < C.code.1.length := by simpa using hi₂
        simp only [bundleBlocks, hofStepBundleBlocks, List.getElem_map, List.getElem_zipIdx,
          Nat.zero_add, List.getElem_range, hi, ↓reduceDIte, tCur]
        by_cases hd : (hofDT C).getD (n + i) 0 = m + 1
        · rw [ite_eq_left hd, ite_eq_left hd]
          exact length_hofEmitGateBundle ..
        · rw [ite_eq_right hd, ite_eq_right hd]
          rfl]
    refine List.sum_le_sum fun g hg => ?_
    have hg' := List.mem_range.mp hg
    simp only [hg', ↓reduceDIte]
    by_cases hdep : (hofDT C).getD (n + g) 0 = m + 1
    · rw [ite_eq_left hdep, decide_eq_true hdep, ite_eq_left rfl]
      have hk_le := arity_le_hofRawMaxFanIn (List.getElem_mem hg')
      have ht_le : tCur ≤ tMax := hofLayerPrecision_mono (Nat.sub_le d (m + 1))
      have hsh_le := hofShiftCount_mono (B := hofB C) hk_le
      rw [← mul_assoc, ← mul_assoc]
      gcongr
    · rw [ite_eq_right hdep]
      exact Nat.zero_le _
  have hcol_wire : (collapseBlocks.flatten.map fun g => Threshold.signature.Arity g.1).sum ≤
      ((List.range C.code.1.length).countP fun g =>
        decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)) *
          (4 * tMax * Jmax * (hofK C + 1) ^ 2) := by
    rw [List.map_flatten, List.sum_flatten, List.map_map, ← hsum_ite]
    simp only [collapseBlocks, hofStepCollapseBlocks, List.map_map]
    refine List.sum_le_sum fun g hg => ?_
    have hg' := List.mem_range.mp hg
    dsimp only [Function.comp_apply]
    by_cases h : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1
    · rw [ite_eq_left h, decide_eq_true ((hcol_iff g).mp h)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Threshold.Op.arity, ↓reduceIte]
      have hb := hprev.bundleOk g hg' (by omega) (by omega)
      have hk_le := arity_le_hofRawMaxFanIn (List.getElem_mem hg')
      have ht_le : hofLayerPrecision (hofK C) (hofE C) (d - m) ≤ tMax :=
        hofLayerPrecision_mono (Nat.sub_le d m)
      have hsh_le := hofShiftCount_mono (B := hofB C) hk_le
      have hoff_le : ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤
          tMax * Jmax * (hofK C + 1) ^ 2 := by rw [hb.1]; gcongr
      nlinarith only [hoff_le]
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have hbun_wire : (bundleBlocks.flatten.map fun g => Threshold.signature.Arity g.1).sum ≤
      ((List.range C.code.1.length).countP fun g => decide ((hofDT C).getD (n + g) 0 = m + 1)) *
        (4 * tMax * Jmax * (hofK C + 1) ^ 2 * hofMaxGateFanIn d C) :=
    (List.sum_le_sum (f := fun g => Threshold.signature.Arity g.1)
        (g := fun _ => hofMaxGateFanIn d C)
        fun g hg => (hgp.1 g (List.mem_append_right _ hg)).1 ▸ hgp.2 g hg).trans <|
      (by simp only [List.map_const', List.sum_replicate, smul_eq_mul] :
          (bundleBlocks.flatten.map fun _ => hofMaxGateFanIn d C).sum =
            bundleBlocks.flatten.length * hofMaxGateFanIn d C).trans_le
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hbun_len)
  have hsCol_add : hofSCol C (m + 1) = hofSCol C m + ((List.range C.code.1.length).countP fun g =>
      decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)) :=
    countP_add_disjoint _ _ _ _ (fun _ _ => by omega) (fun _ _ => by omega)
  have hsLe_add : hofSLe C (m + 1) = hofSLe C m + ((List.range C.code.1.length).countP fun g =>
      decide ((hofDT C).getD (n + g) 0 = m + 1)) :=
    countP_add_disjoint _ _ _ _ (fun _ _ => by omega) (fun _ _ => by omega)
  constructor
  · have hprevSz := hprev.sizeOk
    rw [hofSt_accGates_succ, List.length_append, List.length_append, hsCol_add, hsLe_add,
      Nat.add_mul, Nat.add_mul]
    dsimp only [collapseBlocks, bundleBlocks, tMax, Jmax] at hprevSz hcol_len hbun_len ⊢
    omega
  · have hprevWr := hprev.wireOk
    rw [hofSt_accGates_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
      hsCol_add, hsLe_add, Nat.add_mul, Nat.add_mul]
    dsimp only [collapseBlocks, bundleBlocks, tMax, Jmax,
      hofMaxGateFanIn] at hprevWr hcol_wire hbun_wire ⊢
    omega

private theorem hofEmitLayers_inv (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    ∀ m ≤ d, HofLayerInv d C m := by
  intro m; induction m with
  | zero => intro _; exact hofEmitLayers_inv_zero d C
  | succ m ih =>
    intro hm1
    have hprev := ih (by omega)
    have hgp := (hofEmitLayer_step_gate_props hprev hm1).1
    obtain ⟨hsz, hwr⟩ := hofEmitLayers_inv_step_bounds hprev hm1
    refine ⟨?_, ?_, ?_, ?_, ?_, hofEmitLayers_inv_step_exactOk hprev hm1,
      hofEmitLayers_inv_step_bundleOk hprev hm1, hsz, hwr⟩
    · rw [hofSt_accGates_succ, Program.isCodeFrom_append]
      exact ⟨hprev.wf, Program.isCodeFrom_of_forall fun g hg =>
        ⟨(hgp g hg).1, fun w hw => by simpa only [zero_add] using (hgp g hg).2.1 w hw⟩⟩
    · rw [hofSt_accGates_succ, evalCode_append]
      exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m) (c := 1)
        Threshold.thresholdCost _ _
        (fun g hg w hw => by rw [length_evalCode, List.length_replicate]; exact (hgp g hg).2.1 w hw)
        hprev.tdepth fun g hg => (hgp g hg).2.2.le
    · rw [hofSt_accGates_succ, evalCode_append]
      exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m + 1) (c := 1)
        (1 : Threshold.Op → ℕ) _ _
        (fun g hg w hw => by rw [length_evalCode, List.length_replicate]; exact (hgp g hg).2.1 w hw)
        hprev.rdepth fun _ _ => le_rfl
    · change ((hofSt d C m).exactTab.take n ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_take, hprev.exactLen,
        Nat.min_eq_left (Nat.le_add_right _ _), List.length_map, List.length_range]
    · change (List.replicate n (0, 0) ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_replicate, List.length_map, List.length_zipIdx]

private theorem hofOutWire_eq_and_lt {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    C.code.2.getD 0 0 = (C.outputs 0).toNat ∧ C.code.2.getD 0 0 < n + C.code.1.length := by
  have heq : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    change (List.ofFn fun j : Fin 1 => (C.outputs j).toNat).getD 0 0 = _
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
  exact ⟨heq, heq ▸ C.toNat_outputs_lt 0⟩

private theorem hofOutWire_bundleOk {d n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hinv : HofLayerInv d C d) (h0 : (hofDT C).getD (C.code.2.getD 0 0) 0 ≠ 0)
    (hdd : (hofDT C).getD (C.code.2.getD 0 0) 0 = d) :
    let outWire := C.code.2.getD 0 0
    ∃ hg : outWire - n < C.code.1.length,
      ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - d) *
          hofShiftCount C.code.1[outWire - n].1.arity (hofB C) *
          (C.code.1[outWire - n].1.arity + 1) ^ 2 ∧
      ((hofSt d C d).bundleTab.getD outWire (0, 0)).fst +
          4 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
        n + (hofSt d C d).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
            (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
              (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C d).bundleTab.getD outWire (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - d) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                outWire false).toNat ≤
          ((List.range (2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd)).map fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
                (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd)).map fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
                (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false).toNat).sum ≤
          ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - d) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                outWire false).toNat + hofE C) := by
  have hout_lt := (hofOutWire_eq_and_lt C).2
  have hout_ge : n ≤ C.code.2.getD 0 0 := by
    by_contra hlt
    exact h0 (Circuit.getD_rawDepthTable_input n C.code.1 (by omega))
  have hg : C.code.2.getD 0 0 - n < C.code.1.length := by omega
  have heq : n + (C.code.2.getD 0 0 - n) = C.code.2.getD 0 0 := by omega
  have hb := hinv.bundleOk (C.code.2.getD 0 0 - n) hg (by omega) (by rw [heq]; exact hdd)
  rw [heq] at hb; exact ⟨hg, hb⟩

private theorem isSome_ofCode_compileIntThrCode (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (Circuit.ofCode (σ := Threshold.signature) c.fst 1
      (compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd)).isSome := by
  rcases c with ⟨n, C⟩
  rw [Circuit.isSome_ofCode_iff]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  have hout_lt := (hofOutWire_eq_and_lt C).2
  have hconstF : Program.IsCodeFrom Threshold.signature n 0 [((Threshold.Op.threshold 0 1), [])] ∧
      ([n] : List ℕ).length = 1 ∧ ∀ i ∈ ([n] : List ℕ), i < n + 1 :=
    ⟨⟨⟨rfl, fun _ h => by simp at h⟩, trivial⟩, rfl,
      fun i hi => by rw [List.mem_singleton.mp hi]; omega⟩
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    exact hconstF
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        exact ⟨trivial, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; omega⟩
      · rw [ite_eq_right hlt]
        exact hconstF
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      by_cases hd : outDepth = d
      · rw [ite_eq_left hd]
        obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hd
        refine ⟨(Program.isCodeFrom_append 0 _ _).mpr
            ⟨hinv.wf, ⟨⟨by simp, fun w hw => ?_⟩, trivial⟩⟩,
          rfl, fun i hi => by rw [List.mem_singleton.mp hi, List.length_append]; simp⟩
        simp only [List.mem_map, List.mem_range] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        set st := hofSt d C d
        change (st.bundleTab.getD outWire (0, 0)).fst + 2 * idx < n + (0 + st.accGates.length)
        have hidx' : idx < 2 * (st.bundleTab.getD outWire (0, 0)).snd := hidx
        have hb2 : (st.bundleTab.getD outWire (0, 0)).fst +
            4 * (st.bundleTab.getD outWire (0, 0)).snd ≤ n + st.accGates.length := hb.2.1
        omega
      · rw [ite_eq_right hd]
        have hex := hinv.exactOk outWire hout_lt (Or.inr ⟨by omega, by omega⟩)
        exact ⟨hinv.wf, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; exact hex.1⟩

/-- Compiled depth-`d` unweighted threshold circuit for a fixed input arity `n`. -/
def compileIntThrDepthCircuit (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.ofCode (σ := Threshold.signature) n 1
    (compileIntThrCode d n C.code.fst C.code.snd)).get
    (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)

/-- Executable DAG-shared depth-`d` Hofmeister compiler from `IntThreshold.signature` to unweighted
`Threshold.signature` (falling back to constant `false` on `depth > d`). -/
@[expose] def compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Threshold.signature n 1 :=
  ⟨c.fst, compileIntThrDepthCircuit d c.snd⟩

private theorem code_compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.code =
      compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd := by
  dsimp only [compileIntThrDepth, compileIntThrDepthCircuit]
  exact Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileIntThrCode d c)).symm

/-- Exact semantic correctness of `compileIntThrDepth d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepth {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepth d c).snd.eval Threshold.interpretation =
      c.snd.eval IntThreshold.interpretation := by
  rcases c with ⟨n, C⟩
  dsimp only [compileIntThrDepth] at hd ⊢
  funext x o
  rw [Subsingleton.elim o 0]
  have hcode := code_compileIntThrDepth d ⟨n, C⟩
  change (compileIntThrDepthCircuit d C).code = _ at hcode
  rw [Circuit.eval_eq_getD _ Threshold.interpretation false x 0,
    Circuit.eval_eq_getD C IntThreshold.interpretation false x 0]
  have houtD : ((compileIntThrDepthCircuit d C).outputs 0).toNat =
      (compileIntThrCode d n C.code.1 C.code.2).2.getD 0 0 := by
    rw [← congrArg Prod.snd hcode]
    change _ =
      (List.ofFn fun j : Fin 1 => ((compileIntThrDepthCircuit d C).outputs j).toNat).getD 0 0
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
  rw [houtD, congrArg Prod.fst hcode]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0; set outDepth := (hofDT C).getD outWire 0
  obtain ⟨hout_eq, hout_lt⟩ := hofOutWire_eq_and_lt C
  have hdep_eq : outDepth = C.depth := by
    have hraw := Circuit.rawDepthCode_code_eq_depth C
    have hc2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code, List.ofFn_succ]
    simp only [Circuit.rawDepthCode, hc2, List.foldl_cons, List.foldl_nil, Nat.zero_max] at hraw
    simpa only [outDepth, outWire, hofDT, hc2, List.getD_cons_zero] using hraw
  rw [ite_eq_right (by omega : ¬ d < outDepth)]
  by_cases h0 : outDepth = 0
  · rw [ite_eq_left h0]
    have hlt : outWire < n := by
      by_contra hge
      have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
        (by omega : outWire - n < C.code.1.length)
      rw [show n + (outWire - n) = outWire by omega] at hpos
      dsimp only [outDepth, hofDT] at h0
      omega
    rw [ite_eq_left hlt]
    simp only [List.getD_cons_zero, ← hout_eq]
    rw [evalCode_nil]
    exact (getD_evalCode_of_lt _ _ _ _ (by rw [List.length_ofFn]; exact hlt)).symm
  · rw [ite_eq_right h0]
    have hinv := hofEmitLayers_inv d C d le_rfl
    by_cases hdd : outDepth = d
    · rw [ite_eq_left hdd]
      simp only [List.getD_cons_zero]
      obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
      set b := (hofSt d C d).bundleTab.getD outWire (0, 0)
      set evPrev := evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates
      have hev_len : evPrev.length = n + (hofSt d C d).accGates.length := by
        rw [length_evalCode, List.length_ofFn]
      rw [evalCode_append_singleton, List.getD_append_right _ _ _ _ hev_len.le,
        hev_len, Nat.sub_self, List.getD_cons_zero]
      have hevG := eval_threshold_rawGate evPrev
        ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx) (b.snd + hofE C + 1)
      rw [show ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx).length = 2 * b.snd by
        simp] at hevG
      rw [hevG, List.map_map, ← hout_eq]
      have hbm := hb.2.2 x
      rw [show hofLayerPrecision (hofK C) (hofE C) (d - d) = hofE C + 1 by
        simp [hofLayerPrecision]] at hbm
      exact hof_eval_collapsed_pos hbm.2.1 hbm.2.2 le_rfl
    · rw [ite_eq_right hdd]
      simp only [List.getD_cons_zero, ← hout_eq]
      exact ((hinv.exactOk outWire hout_lt (Or.inr ⟨by omega, by omega⟩)).2.2 x).1

private theorem depthWith_compileIntThrDepth_le (d D : ℕ) (cost : Threshold.Op → ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1)
    (hcost : ∀ m k, cost (.threshold m k) ≤ 1)
    (haccD : HofLayerInv d c.snd d →
      ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
        (List.replicate c.fst 0) (hofSt d c.snd d).accGates, v ≤ D) :
    (compileIntThrDepth d c).snd.depthWith cost ≤ D + 1 := by
  rcases c with ⟨n, C⟩
  refine Circuit.depthWith_le_of_evalCode (σ := Threshold.signature) cost _ ?_
  rw [congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩)]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  have hconstF : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
      (List.replicate n 0) [(.threshold 0 1, [])], v ≤ D + 1 :=
    le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1) cost _ _
      (fun g hg _ hw => by rcases List.mem_singleton.mp hg with rfl; cases hw)
      (fun v hv => by rw [List.eq_of_mem_replicate hv]; omega)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hcost 0 1)
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    exact hconstF
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        intro v hv
        rw [List.eq_of_mem_replicate hv]
        omega
      · rw [ite_eq_right hlt]
        exact hconstF
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]
        dsimp only
        obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
        rw [evalCode_append]
        refine le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1)
          cost _ _ (fun gate hgate w hw => ?_) (haccD hinv)
          (fun gate hgate => by rcases List.mem_singleton.mp hgate with rfl; exact hcost _ _)
        rcases List.mem_singleton.mp hgate with rfl
        simp only [List.mem_map, List.mem_range] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        rw [length_evalCode, List.length_replicate]
        set st := hofSt d C d
        change (st.bundleTab.getD outWire (0, 0)).fst + 2 * idx < n + st.accGates.length
        have hidx' : idx < 2 * (st.bundleTab.getD outWire (0, 0)).snd := hidx
        have hb2 : (st.bundleTab.getD outWire (0, 0)).fst +
            4 * (st.bundleTab.getD outWire (0, 0)).snd ≤ n + st.accGates.length := hb.2.1
        omega
      · rw [ite_eq_right hdd]
        exact fun v hv => (haccD hinv v hv).trans (Nat.le_succ D)

/-- Exact `+1` threshold depth bound (`thresholdCost`-depth `≤ d + 1`) for all circuits. -/
theorem thresholdDepth_compileIntThrDepth_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depthWith Threshold.thresholdCost ≤ d + 1 :=
  depthWith_compileIntThrDepth_le d d Threshold.thresholdCost c (fun _ _ => le_rfl)
    fun hinv => hinv.tdepth

/-- Raw circuit depth bound (`depth ≤ d + 2`, at most one negation layer on original inputs). -/
theorem depth_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depth ≤ d + 2 := by
  rw [← Circuit.depthWith_one]
  exact depthWith_compileIntThrDepth_le d (d + 1) (1 : Threshold.Op → ℕ) c (fun _ _ => le_rfl)
    fun hinv => hinv.rdepth

private theorem hofSLe_SCol_le_size {n : ℕ} (C : Circuit IntThreshold.signature n 1) (d : ℕ) :
    hofSLe C d ≤ C.size ∧ hofSCol C d ≤ C.size := by
  have hs : C.code.1.length = C.size := Circuit.length_code_fst C
  exact ⟨List.countP_le_length.trans_eq (by rw [List.length_range, hs]),
    List.countP_le_length.trans_eq (by rw [List.length_range, hs])⟩

/-- Explicit `O(d)`-degree DAG gate-count bound for `compileIntThrDepth d`. -/
theorem size_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.size ≤
      hofDagSizeBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [← Circuit.length_code_fst, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    ← hofRawMaxBitWidth_eq C, ← hofRawMaxFanIn_eq C]
  dsimp only [compileIntThrCode, hofDagSizeBound]
  set outWire := C.code.2.getD 0 0; set outDepth := (hofDT C).getD outWire 0
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]; simp only [List.length_singleton]; omega
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]; exact Nat.zero_le _
      · rw [ite_eq_right hlt]; simp only [List.length_singleton]; omega
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
      have htCap := hofLayerPrecision_mono_E (K := hofK C)
        (hofRawMaxCollision_le_cap (hofB C) C.code.1) d
      have hsz := hinv.sizeOk
      have hle_base : (hofSt d C d).accGates.length ≤
          n + C.size * (2 + 4 * hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by
        have h1 : hofSCol C d * 2 ≤ C.size * 2 := Nat.mul_le_mul_right 2 hsCol
        have h2 : hofSLe C d * (4 * hofLayerPrecision (hofK C) (hofE C) d *
              hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) ≤
            C.size * (4 * hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d *
              hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by gcongr
        linarith
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]; dsimp only [hofSt, hofK, hofB, hofE, hofDT] at hle_base ⊢
        rw [List.length_append, List.length_singleton]; omega
      · rw [ite_eq_right hdd]; dsimp only [hofSt, hofK, hofB, hofE, hofDT] at hle_base ⊢; omega

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) bound for
`compileIntThrDepth d`. -/
theorem totalFanIn_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.totalFanIn ≤
      hofDagWireBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [totalFanIn_eq_sum_code, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    ← hofRawMaxBitWidth_eq C, ← hofRawMaxFanIn_eq C]
  dsimp only [compileIntThrCode, hofDagWireBound]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    simp [Threshold.Op.arity]
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        exact Nat.zero_le _
      · rw [ite_eq_right hlt]
        simp [Threshold.Op.arity]
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
      set Jmax := hofShiftCount (hofK C) (hofB C)
      set tMax := hofLayerPrecision (hofK C) (hofE C) d
      set tCap := hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d
      set pCap := hofChebyshevBound (hofPrimeFloor (hofK C) + tCap)
      set gateCap := max 1 (2 * hofK C * pCap * tCap * Jmax * (hofK C + 1) ^ 2)
      have htCap : tMax ≤ tCap :=
        hofLayerPrecision_mono_E (K := hofK C) (hofRawMaxCollision_le_cap (hofB C) C.code.1) d
      have hpCap : hofChebyshevBound (hofPrimeFloor (hofK C) + tMax) ≤ pCap :=
        hofChebyshevBound_mono (Nat.add_le_add_left htCap _)
      have hgateCap : hofMaxGateFanIn d C ≤ gateCap := by
        dsimp only [hofMaxGateFanIn, gateCap]
        exact max_le_max le_rfl (by gcongr)
      have hw := hinv.wireOk
      have hbase_le : ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
          n + C.size * (4 * tCap * Jmax * (hofK C + 1) ^ 2 * (1 + gateCap)) := by
        have h1 : hofSCol C d * (4 * tMax * Jmax * (hofK C + 1) ^ 2) ≤
            C.size * (4 * tCap * Jmax * (hofK C + 1) ^ 2) := by gcongr
        have h2 : hofSLe C d * (4 * tMax * Jmax * (hofK C + 1) ^ 2 * hofMaxGateFanIn d C) ≤
            C.size * (4 * tCap * Jmax * (hofK C + 1) ^ 2 * gateCap) := by gcongr
        dsimp only [hofMaxGateFanIn] at h2
        linarith
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]
        dsimp only
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        change ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum +
            2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤ _
        obtain ⟨hg, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
        have hk_le : C.code.1[outWire - n].1.arity ≤ hofK C :=
          arity_le_hofRawMaxFanIn (List.getElem_mem hg)
        have htD_le : hofLayerPrecision (hofK C) (hofE C) (d - d) ≤ tCap :=
          (hofLayerPrecision_mono (Nat.sub_le d d)).trans htCap
        have hsh_le := hofShiftCount_mono (B := hofB C) hk_le
        have hoff_le : ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
            tCap * Jmax * (hofK C + 1) ^ 2 := by
          dsimp only [outWire] at hk_le ⊢
          rw [hb.1]
          gcongr
        have hmul2 : 2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
            2 * tCap * Jmax * (hofK C + 1) ^ 2 := by nlinarith
        dsimp only [hofSt, hofK, hofB, hofE, hofDT, Jmax, tCap, pCap, gateCap] at hbase_le hmul2 ⊢
        omega
      · rw [ite_eq_right hdd]
        dsimp only [hofSt, hofK, hofB, hofE, hofDT, Jmax, tCap, pCap, gateCap] at hbase_le ⊢
        omega

/-! ### 4. Native `MultiTapeTM` polynomial-time compilation certificates -/

private enc_structure encHofLayerState : HofLayerState where
  accGates : (encList (Circuit.encGate encThresholdOp)),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary))

/-- Structured input context for `hofEmitSignedGate`. -/
private structure HofEmitGateCtx where
  /-- Current compilation layer `ℓ ≥ 1`. -/
  ℓ : ℕ
  /-- Precision parameter `tPrev` of the previous layer. -/
  tPrev : ℕ
  /-- Signed perturbation error margin `W * E`. -/
  errMargin : ℕ
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ
  /-- Exact literal wire-pair table for layers `≤ ℓ - 2`. -/
  exactTab : List (ℕ × ℕ)
  /-- Bundle descriptor table for layer `ℓ - 1`. -/
  bundleTab : List (ℕ × ℕ)
  /-- Input wire indices of the gate being emitted. -/
  ws : List ℕ
  /-- Small signed integer weights of the gate being emitted. -/
  weights : List ℤ
  /-- Integer threshold `θ`. -/
  θ : ℤ

private enc_structure encHofEmitGateCtx : HofEmitGateCtx where
  ℓ : encUnary,
  tPrev : encUnary,
  errMargin : encUnary,
  depthTab : (encList encUnary),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary)),
  ws : (encList encNat),
  weights : (encList encIntUnary),
  θ : encIntBin

/-- Structured input context for `hofEmitGateBundle`. -/
private structure HofBundleCtx where
  /-- Current compilation layer `ℓ`. -/
  ℓ : ℕ
  /-- Circuit bit-width bound `B`. -/
  B : ℕ
  /-- Precision parameter `tCur` at layer `ℓ`. -/
  tCur : ℕ
  /-- Precision parameter `tPrev` at layer `ℓ - 1`. -/
  tPrev : ℕ
  /-- Signed perturbation error margin `W * E`. -/
  errMargin : ℕ
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ
  /-- Exact literal wire-pair table. -/
  exactTab : List (ℕ × ℕ)
  /-- Bundle descriptor table. -/
  bundleTab : List (ℕ × ℕ)
  /-- Source `IntThreshold` gate `(op, wires)`. -/
  gate : IntThreshold.Op × List ℕ

private enc_structure encHofBundleCtx : HofBundleCtx where
  ℓ : encUnary,
  B : encUnary,
  tCur : encUnary,
  tPrev : encUnary,
  errMargin : encUnary,
  depthTab : (encList encUnary),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary)),
  gate : (Circuit.encGate encIntThresholdOp)

/-- Structured input context for `hofEmitLayer`. -/
private structure HofLayerCtx where
  /-- Input arity `n`. -/
  n : ℕ
  /-- Circuit bit-width bound `B`. -/
  B : ℕ
  /-- Maximum collision bound `E`. -/
  E : ℕ
  /-- Current compilation layer `ℓ`. -/
  ℓ : ℕ
  /-- Precision parameter `tCur` at layer `ℓ`. -/
  tCur : ℕ
  /-- Precision parameter `tPrev` at layer `ℓ - 1`. -/
  tPrev : ℕ
  /-- Signed perturbation error margin. -/
  errMargin : ℕ
  /-- Source gate list. -/
  gates : List (IntThreshold.Op × List ℕ)
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ
  /-- Previous layer compilation state. -/
  state : HofLayerState

private enc_structure encHofLayerCtx : HofLayerCtx where
  n : encUnary,
  B : encUnary,
  E : encUnary,
  ℓ : encUnary,
  tCur : encUnary,
  tPrev : encUnary,
  errMargin : encUnary,
  gates : (encList (Circuit.encGate encIntThresholdOp)),
  depthTab : (encList encUnary),
  state : encHofLayerState

/-- Structured input context for `hofEmitLayers`. -/
private structure HofLayersIn where
  /-- Input arity `n`. -/
  n : ℕ
  /-- Maximum gate fan-in `K`. -/
  K : ℕ
  /-- Maximum weight bit-width `B`. -/
  B : ℕ
  /-- Maximum collision bound `E`. -/
  E : ℕ
  /-- Source gate list. -/
  gates : List (IntThreshold.Op × List ℕ)
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ

private enc_structure encHofLayersIn : HofLayersIn where
  n : encUnary,
  K : encUnary,
  B : encUnary,
  E : encUnary,
  gates : (encList (Circuit.encGate encIntThresholdOp)),
  depthTab : (encList encUnary)

section PolyTimeCompiler

open ComputableInPolyTime

private theorem cpt_intThresholdOp_weightsBias :
    ComputableInPolyTime (fun op : IntThreshold.Op => (List.ofFn op.weight, op.bias))
      encIntThresholdOp (encProd (encList encIntBin) encIntBin) :=
  (id' (encIn := encIntThresholdOp)).of_enc_eq fun op => (encIntThresholdOp_apply op).symm

private theorem cpt_intThresholdOp_arity :
    ComputableInPolyTime IntThreshold.Op.arity encIntThresholdOp encUnary :=
  ((length (enc := encIntBin)).comp cpt_intThresholdOp_weightsBias.fst').of_enc_eq fun op => by
    simp only [Function.comp_apply, List.length_ofFn]

private theorem cpt_mkThresholdOp :
    ComputableInPolyTime (fun p : ℕ × ℕ => Threshold.Op.threshold p.1 p.2)
      (encProd encUnary encNat) encThresholdOp :=
  (optionSome (encProd encUnary encNat)).of_enc_eq fun p => encThresholdOp_threshold p.1 p.2

private theorem cpt_hofListMax :
    ComputableInPolyTime (List.foldl max 0) (encList encUnary) encUnary :=
  foldl' id' (const 0) (by polytime) (B := fun l => (encList encUnary l).length)
    (by growth_poly) fun l i _ => by
    rw [encUnary_apply, List.length_replicate]
    refine List.foldl_max_le (Nat.zero_le _) fun x hx => ?_
    have hmem : x ∈ l := List.mem_of_mem_take hx
    have hle : x ≤ (l.map fun y => 2 * (encUnary y).length + 1).sum :=
      (by enc_len : x ≤ 2 * (encUnary x).length + 1).trans
        (List.le_sum_of_mem (List.mem_map_of_mem hmem))
    rw [length_encList]
    omega

private theorem cpt_intThresholdBitWidth :
    ComputableInPolyTime intThresholdBitWidth encIntThresholdOp encUnary := by
  have _ := cpt_hofListMax
  have h : ComputableInPolyTime (fun p : List ℤ × ℤ =>
      max p.2.natAbs.size ((p.1.map fun w => w.natAbs.size).foldl max 0))
      (encProd (encList encIntBin) encIntBin) encUnary := by polytime
  exact (h.comp cpt_intThresholdOp_weightsBias).of_enc_eq fun op => congrArg encUnary (by
    unfold intThresholdBitWidth
    simp only [Function.comp_apply, List.map_ofFn]
    rfl)

private theorem cpt_hofRawMaxBitWidth :
    ComputableInPolyTime hofRawMaxBitWidth (encList (Circuit.encGate encIntThresholdOp))
      encUnary := by
  have _ := cpt_hofListMax
  have _ := cpt_intThresholdBitWidth
  exact (show ComputableInPolyTime (fun gates : List (IntThreshold.Op × List ℕ) =>
      (gates.map fun g => intThresholdBitWidth g.1).foldl max 0) _ _ by polytime).of_enc_eq
    fun gates => congrArg encUnary (by unfold hofRawMaxBitWidth; rw [← List.foldl_map])

private theorem cpt_hofRawMaxFanIn :
    ComputableInPolyTime hofRawMaxFanIn (encList (Circuit.encGate encIntThresholdOp))
      encUnary := by
  have _ := cpt_hofListMax
  have _ := cpt_intThresholdOp_arity
  exact (show ComputableInPolyTime (fun gates : List (IntThreshold.Op × List ℕ) =>
      (gates.map fun g => g.1.arity).foldl max 0) _ _ by polytime).of_enc_eq
    fun gates => congrArg encUnary (by unfold hofRawMaxFanIn; rw [← List.foldl_map])

private theorem cpt_hofShiftCount :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofShiftCount p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold hofShiftCount; polytime

private theorem cpt_hofPrimeFloor : ComputableInPolyTime hofPrimeFloor encUnary encUnary := by
  unfold hofPrimeFloor; polytime

private theorem cpt_hofChebyshevBound :
    ComputableInPolyTime hofChebyshevBound encUnary encUnary := by
  unfold hofChebyshevBound; polytime

private theorem cpt_hofCollisionBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofCollisionBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have hlogB : ComputableInPolyTime (fun p : ℕ × ℕ => hofLogBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    unfold hofLogBound hofShiftCount
    have hsq : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + 3) ^ 2)
        (encProd encUnary encUnary) encUnary :=
      (show ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + 3) * (p.1 + 3)) _ _ by polytime).of_enc_eq
        fun p => congrArg encUnary (by ring)
    polytime
  unfold hofCollisionBound hofPrimeFloor hofShiftCount; polytime

private theorem cpt_hofRawMaxCollision :
    ComputableInPolyTime (fun p : ℕ × List (IntThreshold.Op × List ℕ) => hofRawMaxCollision p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate encIntThresholdOp))) encUnary := by
  have _ := cpt_hofListMax
  have _ := cpt_hofCollisionBound
  have _ := cpt_intThresholdOp_arity
  exact (show ComputableInPolyTime (fun p : ℕ × List (IntThreshold.Op × List ℕ) =>
      (p.2.map fun g => hofCollisionBound g.1.arity p.1).foldl max 0) _ _ by polytime).of_enc_eq
    fun p => congrArg encUnary (by unfold hofRawMaxCollision; rw [← List.foldl_map])

private theorem cpt_hofPrimePool :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofPrimePool p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) := by
  have hub : ComputableInPolyTime (fun p : ℕ × ℕ => hofChebyshevBound (hofPrimeFloor p.1 + p.2) + 1)
      (encProd encUnary encUnary) encUnary := by
    unfold hofChebyshevBound hofPrimeFloor; polytime
  have htest : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => decide (hofPrimeFloor q.1.1 < q.2) && decide q.2.Prime)
      (encProd (encProd encUnary encUnary) encUnary) encBool :=
    bool_and' (unary_lt' (cpt_hofPrimeFloor.comp ((fst _ _).fst')) (snd _ _))
      (unary_decide_prime.comp (snd _ _))
  exact listTakeWithInput (filterWithInput (test := fun (p : ℕ × ℕ) (x : ℕ) =>
    decide (hofPrimeFloor p.1 < x) && decide x.Prime) (range.comp hub) htest)
    (snd encUnary encUnary)

private theorem cpt_hofLayerPrecision (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofLayerPrecision p.1 p.2 r)
      (encProd encUnary encUnary) encUnary := by
  induction r with
  | zero => unfold hofLayerPrecision; polytime
  | succ r ih =>
    have hK := fst encUnary encUnary; have hE := snd encUnary encUnary
    have hW := unary_mul' hK
      (cpt_hofChebyshevBound.comp (unary_add' (cpt_hofPrimeFloor.comp hK) ih))
    exact (unary_max.comp ((unary_add' hE (const 1)).prod
      (unary_add' (unary_mul' (unary_mul' (const 2) hW) hE) (const 1)))).of_enc_eq fun _ => rfl

private theorem cpt_hofLayerWeightCap (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofLayerWeightCap p.1 p.2 r)
      (encProd encUnary encUnary) encUnary := by
  have _ := cpt_hofChebyshevBound
  have _ := cpt_hofPrimeFloor
  have _ := cpt_hofLayerPrecision r
  unfold hofLayerWeightCap
  polytime

private theorem foldl_prefixSums_eq (start : ℕ) (ls : List ℕ) :
    ls.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start) =
      (hofPrefixSums start ls, start + ls.sum) := by
  induction ls using List.reverseRecOn with
  | nil => simp [hofPrefixSums]
  | append_singleton rest sz ih =>
    have happ (s : ℕ) (l : List ℕ) :
        hofPrefixSums s (l ++ [sz]) = hofPrefixSums s l ++ [s + l.sum] := by
      induction l generalizing s with
      | nil => simp [hofPrefixSums]
      | cons a tl iht =>
        simp only [List.cons_append, hofPrefixSums, iht, List.sum_cons, Nat.add_assoc]
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, happ, List.sum_append,
      List.sum_singleton, Nat.add_assoc]

private theorem cpt_hofPrefixSums :
    ComputableInPolyTime (fun p : ℕ × List ℕ => hofPrefixSums p.1 p.2)
      (encProd encUnary (encList encUnary)) (encList encUnary) := by
  have hstep : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => (p.1.1 ++ [p.1.2], p.1.2 + p.2))
      (encProd (encProd (encList encUnary) encUnary) encUnary)
      (encProd (encList encUnary) encUnary) := by polytime
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        p.2.foldl (fun (q : List ℕ × ℕ) sz => (q.1 ++ [q.2], q.2 + sz)) ([], p.1))
      (encProd encUnary (encList encUnary)) (encProd (encList encUnary) encUnary) := by
    refine foldl' (snd encUnary (encList encUnary)) ((const []).prod (fst _ _)) hstep
      (B := fun p => let L := (encProd encUnary (encList encUnary) p).length
        2 * (L * (2 * (2 * L) + 1)) + 1 + 2 * L) (by growth_poly) fun p i _ => ?_
    set L := p.2.take i; set N := (encProd encUnary (encList encUnary) p).length
    have hp1 : p.1 ≤ N := by
      simpa only [encUnary_apply, List.length_replicate] using
        length_le_encProd_left encUnary (encList encUnary) p
    have hLlen : L.length ≤ N :=
      (by simp only [L, List.length_take]; exact Nat.min_le_right _ _ : L.length ≤ p.2.length).trans
        ((SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.2).trans
          (length_le_encProd_right encUnary (encList encUnary) p))
    have hsum_le : p.2.sum ≤ (encList encUnary p.2).length := by
      rw [length_encList]
      have : p.2.sum ≤ (p.2.map fun x => 2 * (encUnary x).length + 1).sum := by
        simpa only [List.map_id] using List.sum_le_sum (l := p.2) (f := id)
          (g := fun x => 2 * (encUnary x).length + 1) fun x _ => by enc_len [id_eq]
      omega
    have hLsum : L.sum ≤ N :=
      (List.Sublist.sum_le_sum (List.take_sublist i p.2) (fun _ _ => Nat.zero_le _)).trans
        (hsum_le.trans (length_le_encProd_right encUnary (encList encUnary) p))
    rw [foldl_prefixSums_eq, length_encProd]
    have hlistLe : (encList encUnary (hofPrefixSums p.1 L)).length ≤ N * (2 * (2 * N) + 1) := by
      refine (length_encList_le encUnary _ (b := 2 * N) fun v hv => ?_).trans
        (by rw [length_hofPrefixSums]; exact Nat.mul_le_mul_right _ hLlen)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hj' : j < L.length := by rwa [length_hofPrefixSums] at hj
      have hget := getD_hofPrefixSums p.1 L hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hget
      have htake := List.Sublist.sum_le_sum (List.take_sublist j L) (fun _ _ => Nat.zero_le _)
      rw [hget, encUnary_apply, List.length_replicate]; omega
    enc_len
  exact hfold.fst'.of_enc_eq fun p => congrArg (encList encUnary) (by rw [foldl_prefixSums_eq])

private theorem cpt_trunc2 :
    ComputableInPolyTime (fun p : ℤ × ℕ => trunc2 p.1 p.2)
      (encProd encIntBin encUnary) encIntBin := by
  have h1 : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1 < 0))
      (encProd encIntBin encUnary) encBool := by polytime
  have h2 : ComputableInPolyTime (fun p : ℤ × ℕ => p.1.natAbs >>> p.2)
      (encProd encIntBin encUnary) encNat :=
    binary_shiftRight' (by polytime) (unary_to_binary.comp (by polytime))
  exact (intBin_signMagnitude' h1 h2).of_enc_eq fun p => congrArg encIntBin (by
    unfold trunc2
    simp only [Nat.shiftRight_eq_div_pow]
    by_cases h : 0 ≤ p.1 <;> simp [h, show p.1 < 0 ↔ ¬ 0 ≤ p.1 by omega])

private theorem cpt_hofMixedCoeff :
    ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => hofMixedCoeff p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntBin) encUnary) encIntBin := by
  have _ := cpt_trunc2
  unfold hofMixedCoeff
  polytime

private theorem cpt_hofPosLane {α : Type} {enc : α ↪ List Bool}
    {fBase fOff : α → ℕ} (hBase : ComputableInPolyTime fBase enc encNat)
    (hOff : ComputableInPolyTime fOff enc encUnary) :
    ComputableInPolyTime (fun a => (List.range (2 * fOff a)).map fun idx => fBase a + 2 * idx)
      enc (encList encNat) :=
  mapWith (show ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 2 * p.2)
    (encProd encNat encUnary) encNat by polytime) hBase (by polytime)

private theorem cpt_hofNegLane {α : Type} {enc : α ↪ List Bool}
    {fBase fOff : α → ℕ} (hBase : ComputableInPolyTime fBase enc encNat)
    (hOff : ComputableInPolyTime fOff enc encUnary) :
    ComputableInPolyTime (fun a => (List.range (2 * fOff a)).map fun idx => fBase a + 2 * idx + 1)
      enc (encList encNat) :=
  mapWith (show ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 2 * p.2 + 1)
    (encProd encNat encUnary) encNat by polytime) hBase (by polytime)

private theorem cpt_hofPrevLayerCond {α : Type} {enc : α ↪ List Bool}
    {fℓ fdu : α → ℕ} (hℓ : ComputableInPolyTime fℓ enc encUnary)
    (hdu : ComputableInPolyTime fdu enc encUnary) :
    ComputableInPolyTime (fun a => decide (2 ≤ fℓ a ∧ fdu a = fℓ a - 1)) enc encBool := by
  polytime

private theorem cpt_hofEmitSignedGate :
    ComputableInPolyTime
      (fun ctx : HofEmitGateCtx =>
        hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin
          ctx.depthTab ctx.exactTab ctx.bundleTab ctx.ws ctx.weights ctx.θ)
      encHofEmitGateCtx (Circuit.encGate encThresholdOp) := by
  have hpairs : ComputableInPolyTime (fun c : HofEmitGateCtx => c.ws.zip c.weights)
      encHofEmitGateCtx (encList (encProd encNat encIntUnary)) :=
    (zip encNat encIntUnary).comp
      ((by polytime : ComputableInPolyTime HofEmitGateCtx.ws encHofEmitGateCtx
          (encList encNat)).prod
        (by polytime : ComputableInPolyTime HofEmitGateCtx.weights encHofEmitGateCtx
          (encList encIntUnary)))
  let encQ := encProd encHofEmitGateCtx (encProd encNat encIntUnary)
  have hu : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.2.1)
      encQ encNat := by polytime
  have hα : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.2.2)
      encQ encIntUnary := by polytime
  have htPrevq : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.tPrev)
      encQ encUnary := by polytime
  have hcond := cpt_hofPrevLayerCond
    (by polytime : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.ℓ) encQ encUnary)
    (listGetD_binary (encA := encUnary) 0
      (by polytime : ComputableInPolyTime
        (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.depthTab) encQ (encList encUnary)) hu)
  have hbu := listGetD_binary (encA := encProd encNat encUnary) (0, 0)
    (by polytime : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.bundleTab) encQ (encList (encProd encNat encUnary)))
    hu
  have hintToBin : ComputableInPolyTime (id : ℤ → ℤ) encIntUnary encIntBin :=
    (intBin_signMagnitude' int_neg (unary_to_binary.comp int_natAbs)).of_enc_eq fun z =>
      congrArg encIntBin (by
        simp only [Function.comp_apply, id_eq]
        by_cases h : z < 0
        · simp [h, Int.ofNat_natAbs_of_nonpos h.le]
        · simp [h, Int.natAbs_of_nonneg (not_lt.mp h)])
  have hw_nn := intBin_le' (const (0 : ℤ))
    (intBin_mul' (intBin_natCast_unary.comp htPrevq) (hintToBin.comp hα))
  have hw_abs : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) => ((q.1.tPrev : ℤ) * q.2.2).natAbs) encQ encUnary :=
    (unary_mul' htPrevq (int_natAbs.comp hα)).of_enc_eq fun _ =>
      congrArg encUnary (by simp [Int.natAbs_mul])
  have hα_nn : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) => decide (0 ≤ q.2.2)) encQ encBool :=
    (bool_not.comp (int_neg.comp hα)).of_enc_eq fun q => congrArg encBool (by
      by_cases h : q.2.2 < 0
      · simp [h]
      · simp [h, not_lt.mp h])
  have hlane := hα_nn.ite' (cpt_hofPosLane hbu.fst' hbu.snd') (cpt_hofNegLane hbu.fst' hbu.snd')
  have hexu := listGetD_binary (encA := encProd encNat encNat) (0, 0)
    (by polytime : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.exactTab) encQ (encList (encProd encNat encNat))) hu
  have hallWires := flatMapWith
    (hcond.ite' ((flatten encNat).comp (replicate (int_natAbs.comp hα) hlane))
      (hw_nn.ite' (replicate hw_abs hexu.fst') (replicate hw_abs hexu.snd'))) id' hpairs
  have hadj := intBin_sum.comp (mapWith
    (hcond.ite' (intBin_natCast_unary.comp (unary_mul' (int_natAbs.comp hα) hbu.snd'))
      (hw_nn.ite' (const (encOut := encIntBin) (0 : ℤ))
        (intBin_natCast_unary.comp hw_abs))) id' hpairs)
  have hM := (length (enc := encNat)).comp hallWires
  have hrhs := intBin_add' (intBin_sub'
    (intBin_mul' (intBin_natCast_unary.comp (by polytime :
        ComputableInPolyTime HofEmitGateCtx.tPrev encHofEmitGateCtx encUnary))
      (by polytime : ComputableInPolyTime HofEmitGateCtx.θ encHofEmitGateCtx encIntBin))
    (intBin_natCast_unary.comp (by polytime :
      ComputableInPolyTime HofEmitGateCtx.errMargin encHofEmitGateCtx encUnary))) hadj
  have hcutoff := (intBin_le' hrhs (const (0 : ℤ))).ite' (const (encOut := encNat) 0)
    ((intBin_lt' (intBin_natCast_unary.comp hM) hrhs).ite'
      (unary_to_binary.comp (unary_add' hM (const 1))) (intBin_toNat.comp hrhs))
  exact ((cpt_mkThresholdOp.comp (hM.prod hcutoff)).prod hallWires).of_enc_eq fun ctx =>
    congrArg (Circuit.encGate encThresholdOp) (by
      unfold hofEmitSignedGate
      simp only [Function.comp_apply, id_eq, decide_eq_true_eq])

private theorem cpt_hofEmitGateBundle :
    ComputableInPolyTime
      (fun ctx : HofBundleCtx =>
        hofEmitGateBundle ctx.ℓ ctx.B ctx.tCur ctx.tPrev ctx.errMargin
          ctx.depthTab ctx.exactTab ctx.bundleTab ctx.gate.1 ctx.gate.2)
      encHofBundleCtx (encList (Circuit.encGate encThresholdOp)) := by
  have hop : ComputableInPolyTime (fun c : HofBundleCtx => c.gate.1)
      encHofBundleCtx encIntThresholdOp := by polytime
  have hk := cpt_intThresholdOp_arity.comp hop
  have hJ := cpt_hofShiftCount.comp
    (hk.prod (by polytime : ComputableInPolyTime HofBundleCtx.B encHofBundleCtx encUnary))
  have hP := cpt_hofPrimePool.comp
    (hk.prod (by polytime : ComputableInPolyTime HofBundleCtx.tCur encHofBundleCtx encUnary))
  let encP1 := encProd encHofBundleCtx encUnary
  let encP2 := encProd encP1 encUnary
  let encP3 := encProd encP2 encUnary
  let encP4 := encProd encP3 encUnary
  have hp4_q := snd encP3 encUnary
  have hp4_j := (fst encP3 encUnary).fst'.snd'
  have hp4_p := (fst encP3 encUnary).fst'.fst'.snd'
  have hp4_c := (fst encP3 encUnary).fst'.fst'.fst'
  have hp4_k := hk.comp hp4_c
  have hc0 : ComputableInPolyTime (fun p : ℕ × ℤ => hofCoeff0 p.1 p.2)
      (encProd encUnary encIntBin) encIntBin :=
    (intBin_mul' (intBin_neg.comp (intBin_natCast_unary.comp (unary_add' (fst _ _) (const 2))))
      (intBin_add' (intBin_mul' (const (2 : ℤ)) (snd _ _)) (const 1))).of_enc_eq fun _ => rfl
  have hcW : ComputableInPolyTime (fun p : ℕ × ℤ => hofCoeffW p.1 p.2)
      (encProd encUnary encIntBin) encIntBin :=
    (intBin_mul' (intBin_mul' (const (2 : ℤ))
      (intBin_natCast_unary.comp (unary_add' (fst _ _) (const 2))))
      (snd _ _)).of_enc_eq fun _ => rfl
  have hp4_r0 := intBin_emodNat' (cpt_hofMixedCoeff.comp ((hp4_k.prod (hc0.comp
    (hp4_k.prod (cpt_intThresholdOp_weightsBias.snd'.comp (hop.comp hp4_c))))).prod hp4_j))
    (unary_to_binary.comp hp4_p)
  have hposElem : ComputableInPolyTime (fun a : ((ℕ × ℕ) × ℕ) × ℤ =>
      ((min a.1.1.2 ((hofMixedCoeff a.1.1.1 a.2 a.1.2 % (a.1.1.2 : ℤ)).toNat) : ℕ) : ℤ))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encIntBin) encIntUnary := by
    let encA := encProd (encProd (encProd encUnary encUnary) encUnary) encIntBin
    have ha1 := (id' (encIn := encA)).fst'
    exact int_natCast.comp (binary_min_unary' ha1.fst'.snd'
      (intBin_emodNat' (cpt_hofMixedCoeff.comp ((ha1.fst'.fst'.prod (snd _ _)).prod ha1.snd'))
        (unary_to_binary.comp ha1.fst'.snd')))
  have hp4_posW := mapWith hposElem ((hp4_k.prod hp4_p).prod hp4_j)
    (mapWith hcW hp4_k (cpt_intThresholdOp_weightsBias.fst'.comp (hop.comp hp4_c)))
  have hp4_negW := (map ((int_sub.comp ((const (0 : ℤ)).prod id')).of_enc_eq (g := fun z : ℤ => -z)
    fun z => congrArg encIntUnary (Int.zero_sub z).symm)).comp hp4_posW
  have hp4_lo : ComputableInPolyTime (fun s : (((HofBundleCtx × ℕ) × ℕ) × ℕ) × ℕ =>
      hofIntervalLo s.1.1.1.1.gate.1.arity (s.1.2 + 1)) encP4 encUnary := by
    unfold hofIntervalLo; polytime
  have hp4_hi : ComputableInPolyTime (fun s : (((HofBundleCtx × ℕ) × ℕ) × ℕ) × ℕ =>
      hofIntervalHi s.1.1.1.1.gate.1.arity (s.1.2 + 1)) encP4 encUnary := by
    unfold hofIntervalHi; polytime
  have hp4_qp := unary_to_binary.comp (unary_mul' hp4_q hp4_p)
  have hp4_θPos := intBin_sub'
    (intBin_natCast.comp (binary_add' hp4_qp (unary_to_binary.comp hp4_lo)))
    (intBin_natCast.comp hp4_r0)
  have hp4_θNeg := intBin_sub' (intBin_natCast.comp hp4_r0)
    (intBin_natCast.comp (binary_add' hp4_qp (unary_to_binary.comp hp4_hi)))
  have mkEmit {fw : (((HofBundleCtx × ℕ) × ℕ) × ℕ) × ℕ → List ℤ}
      {fθ : (((HofBundleCtx × ℕ) × ℕ) × ℕ) × ℕ → ℤ}
      (hw : ComputableInPolyTime fw encP4 (encList encIntUnary))
      (hθ : ComputableInPolyTime fθ encP4 encIntBin) :=
    cpt_hofEmitSignedGate.comp (by polytime : ComputableInPolyTime
      (fun s : (((HofBundleCtx × ℕ) × ℕ) × ℕ) × ℕ =>
        HofEmitGateCtx.mk s.1.1.1.1.ℓ s.1.1.1.1.tPrev s.1.1.1.1.errMargin s.1.1.1.1.depthTab
          s.1.1.1.1.exactTab s.1.1.1.1.bundleTab s.1.1.1.1.gate.2 (fw s) (fθ s))
      encP4 encHofEmitGateCtx)
  have hquad4 := cons' (mkEmit hp4_posW hp4_θPos)
    (cons' (mkEmit hp4_negW (intBin_sub' (const 1) hp4_θPos))
      (cons' (mkEmit hp4_negW hp4_θNeg)
        (cons' (mkEmit hp4_posW (intBin_sub' (const 1) hp4_θNeg)) (const []))))
  have hloopQ := flatMapWith hquad4 id'
    (range.comp (unary_add' (hk.comp ((id' (encIn := encP3)).fst'.fst'.fst')) (const 1)))
  have hloopIdx := flatMapWith hloopQ id'
    (range.comp (unary_add' (hk.comp ((id' (encIn := encP2)).fst'.fst')) (const 1)))
  have hloopJ := flatMapWith hloopIdx id' (range.comp (hJ.comp ((id' (encIn := encP1)).fst')))
  refine (flatMapWith hloopJ id' hP).of_enc_eq fun ctx => congrArg _ ?_
  unfold hofEmitGateBundle
  dsimp only [Function.comp_apply, id_eq]
  refine List.flatMap_congr fun p hp => List.flatMap_congr fun j _ => ?_
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (mem_hofPrimePool_spec hp).1.pos
  have hposEq : (((List.ofFn ctx.gate.1.weight).map (hofCoeffW ctx.gate.1.arity)).map fun c =>
      ((min p (hofMixedCoeff ctx.gate.1.arity c j % (p : ℤ)).toNat : ℕ) : ℤ)) =
      ((List.ofFn fun i => hofCoeffW ctx.gate.1.arity (ctx.gate.1.weight i)).map fun c =>
        ((hofMixedCoeff ctx.gate.1.arity c j % (p : ℤ)).toNat : ℤ)) := by
    rw [List.map_ofFn]
    exact List.map_congr_left fun c _ => by
      have := Int.emod_lt_of_pos (hofMixedCoeff ctx.gate.1.arity c j) hpZ_pos
      have := Int.emod_nonneg (hofMixedCoeff ctx.gate.1.arity c j) hpZ_pos.ne'
      rw [Nat.min_eq_right (by omega)]
  exact List.flatMap_congr fun _ _ => List.flatMap_congr fun _ _ => by simp only [hposEq]

private theorem cpt_hofEmitLayer :
    ComputableInPolyTime
      (fun ctx : HofLayerCtx =>
        hofEmitLayer ctx.n ctx.B ctx.E ctx.ℓ ctx.tCur ctx.tPrev ctx.errMargin
          ctx.gates ctx.depthTab ctx.state)
      encHofLayerCtx encHofLayerState := by
  have hn : ComputableInPolyTime HofLayerCtx.n encHofLayerCtx encUnary := by polytime
  have hB : ComputableInPolyTime HofLayerCtx.B encHofLayerCtx encUnary := by polytime
  have htCur : ComputableInPolyTime HofLayerCtx.tCur encHofLayerCtx encUnary := by polytime
  have hE : ComputableInPolyTime HofLayerCtx.E encHofLayerCtx encUnary := by polytime
  have hℓ : ComputableInPolyTime HofLayerCtx.ℓ encHofLayerCtx encUnary := by polytime
  have hdt : ComputableInPolyTime HofLayerCtx.depthTab encHofLayerCtx (encList encUnary) := by
    polytime
  have hacc : ComputableInPolyTime (fun c : HofLayerCtx => c.state.accGates) encHofLayerCtx
      (encList (Circuit.encGate encThresholdOp)) := by polytime
  have hexTab : ComputableInPolyTime (fun c : HofLayerCtx => c.state.exactTab) encHofLayerCtx
      (encList (encProd encNat encNat)) := by polytime
  have hbunTab : ComputableInPolyTime (fun c : HofLayerCtx => c.state.bundleTab) encHofLayerCtx
      (encList (encProd encNat encUnary)) := by polytime
  have hgates : ComputableInPolyTime HofLayerCtx.gates encHofLayerCtx
      (encList (Circuit.encGate encIntThresholdOp)) := by polytime
  have hs := (length (enc := Circuit.encGate encIntThresholdOp)).comp hgates
  have hstartCol := unary_add' hn ((length (enc := Circuit.encGate encThresholdOp)).comp hacc)
  have hdtAt {α : Type} {enc : α ↪ List Bool} {fc : α → HofLayerCtx} {fg : α → ℕ}
      (hfc : ComputableInPolyTime fc enc encHofLayerCtx)
      (hfg : ComputableInPolyTime fg enc encUnary) :=
    (listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((hdt.comp hfc).prod (unary_add' (hn.comp hfc) hfg))
  have hprevCond {α : Type} {enc : α ↪ List Bool} {fc : α → HofLayerCtx} {fg : α → ℕ}
      (hfc : ComputableInPolyTime fc enc encHofLayerCtx)
      (hfg : ComputableInPolyTime fg enc encUnary) :=
    cpt_hofPrevLayerCond (hℓ.comp hfc) (hdtAt hfc hfg)
  have hcurCond {α : Type} {enc : α ↪ List Bool} {fc : α → HofLayerCtx} {fg : α → ℕ}
      (hfc : ComputableInPolyTime fc enc encHofLayerCtx)
      (hfg : ComputableInPolyTime fg enc encUnary) :=
    decide_eq' (hdtAt hfc hfg) (hℓ.comp hfc)
  have hcolBlkStep : ComputableInPolyTime
      (fun q : HofLayerCtx × ℕ =>
        let u := q.1.n + q.2
        if decide (2 ≤ q.1.ℓ ∧ q.1.depthTab.getD u 0 = q.1.ℓ - 1) then
          let b := q.1.state.bundleTab.getD u (0, 0)
          [(.threshold (2 * b.2) (b.2 + q.1.E + 1),
              (List.range (2 * b.2)).map fun idx => b.1 + 2 * idx),
           (.threshold (2 * b.2) (b.2 - q.1.E),
              (List.range (2 * b.2)).map fun idx => b.1 + 2 * idx + 1)]
        else [])
      (encProd encHofLayerCtx encUnary) (encList (Circuit.encGate encThresholdOp)) := by
    have hq1 := fst encHofLayerCtx encUnary
    have hq2 := snd encHofLayerCtx encUnary
    have hb := (listGetD (encA := encProd encNat encUnary)
        (encL := encList (encProd encNat encUnary)) (0, 0)).comp
      ((hbunTab.comp hq1).prod (unary_add' (hn.comp hq1) hq2))
    have hEq := hE.comp hq1
    have hop1 := cpt_mkThresholdOp.comp
      ((unary_mul' (const 2) hb.snd').prod
        (unary_to_binary.comp (unary_add' (unary_add' hb.snd' hEq) (const 1))))
    have hop2 := cpt_mkThresholdOp.comp
      ((unary_mul' (const 2) hb.snd').prod (unary_to_binary.comp (unary_sub' hb.snd' hEq)))
    exact (hprevCond hq1 hq2).ite'
      (cons' (hop1.prod (cpt_hofPosLane hb.fst' hb.snd'))
        (cons' (hop2.prod (cpt_hofNegLane hb.fst' hb.snd')) (const [])))
      (const [])
  have hcolBlocks := mapWith hcolBlkStep id' (range.comp hs)
  have hcolBases := cpt_hofPrefixSums.comp
    (hstartCol.prod ((map (length (enc := Circuit.encGate encThresholdOp))).comp hcolBlocks))
  have hcolFlat := (flatten (Circuit.encGate encThresholdOp)).comp hcolBlocks
  have hexStep : ComputableInPolyTime
      (fun q : (HofLayerCtx × List ℕ) × ℕ =>
        let u := q.1.1.n + q.2
        if decide (2 ≤ q.1.1.ℓ ∧ q.1.1.depthTab.getD u 0 = q.1.1.ℓ - 1) then
          (q.1.2.getD q.2 0, q.1.2.getD q.2 0 + 1)
        else q.1.1.state.exactTab.getD u (0, 0))
      (encProd (encProd encHofLayerCtx (encList encUnary)) encUnary) (encProd encNat encNat) := by
    have hq1 := (fst (encProd encHofLayerCtx (encList encUnary)) encUnary).fst'
    have hq2 := snd (encProd encHofLayerCtx (encList encUnary)) encUnary
    have hb := (listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      (((fst (encProd encHofLayerCtx (encList encUnary)) encUnary).snd').prod hq2)
    have hold := (listGetD (encA := encProd encNat encNat)
        (encL := encList (encProd encNat encNat)) (0, 0)).comp
      ((hexTab.comp hq1).prod (unary_add' (hn.comp hq1) hq2))
    exact (hprevCond hq1 hq2).ite'
      ((unary_to_binary.comp hb).prod (unary_to_binary.comp (unary_add' hb (const 1)))) hold
  have hex' := listAppend' (listTakeWithInput hexTab hn)
    (mapWith hexStep (id'.prod hcolBases) (range.comp hs))
  have hstartBun := unary_add' hstartCol
    ((length (enc := Circuit.encGate encThresholdOp)).comp hcolFlat)
  have hbunBlkStep : ComputableInPolyTime
      (fun q : HofLayerCtx × ((IntThreshold.Op × List ℕ) × ℕ) =>
        if decide (q.1.depthTab.getD (q.1.n + q.2.2) 0 = q.1.ℓ) then
          hofEmitGateBundle q.1.ℓ q.1.B q.1.tCur q.1.tPrev q.1.errMargin q.1.depthTab
            q.1.state.exactTab q.1.state.bundleTab q.2.1.1 q.2.1.2
        else [])
      (encProd encHofLayerCtx (encProd (Circuit.encGate encIntThresholdOp) encUnary))
      (encList (Circuit.encGate encThresholdOp)) := by
    let encQ := encProd encHofLayerCtx (encProd (Circuit.encGate encIntThresholdOp) encUnary)
    have hmk : ComputableInPolyTime (fun q : HofLayerCtx × ((IntThreshold.Op × List ℕ) × ℕ) =>
        HofBundleCtx.mk q.1.ℓ q.1.B q.1.tCur q.1.tPrev q.1.errMargin q.1.depthTab
          q.1.state.exactTab q.1.state.bundleTab q.2.1) encQ encHofBundleCtx := by
      clear hn hE hℓ hdt hacc hexTab hbunTab hgates hs hstartCol hdtAt hprevCond hcurCond
        hcolBlkStep hcolBlocks hcolBases hcolFlat hexStep hex' hstartBun
      polytime
    exact (hcurCond (fst _ _) (snd _ _).snd').ite' (cpt_hofEmitGateBundle.comp hmk) (const [])
  have hzipG := (zipIdx (Circuit.encGate encIntThresholdOp)).comp hgates
  have hbunBlocks := mapWith hbunBlkStep id' hzipG
  have hbunBases := cpt_hofPrefixSums.comp
    (hstartBun.prod ((map (length (enc := Circuit.encGate encThresholdOp))).comp hbunBlocks))
  have hbunFlat := (flatten (Circuit.encGate encThresholdOp)).comp hbunBlocks
  have hbunTabStep : ComputableInPolyTime
      (fun q : (HofLayerCtx × List ℕ) × ((IntThreshold.Op × List ℕ) × ℕ) =>
        if decide (q.1.1.depthTab.getD (q.1.1.n + q.2.2) 0 = q.1.1.ℓ) then
          (q.1.2.getD q.2.2 0,
            q.1.1.tCur * hofShiftCount q.2.1.1.arity q.1.1.B *
              ((q.2.1.1.arity + 1) * (q.2.1.1.arity + 1)))
        else (0, 0))
      (encProd (encProd encHofLayerCtx (encList encUnary))
        (encProd (Circuit.encGate encIntThresholdOp) encUnary))
      (encProd encNat encUnary) := by
    have hq1 := fst (encProd encHofLayerCtx (encList encUnary))
      (encProd (Circuit.encGate encIntThresholdOp) encUnary)
    have hq2 := snd (encProd encHofLayerCtx (encList encUnary))
      (encProd (Circuit.encGate encIntThresholdOp) encUnary)
    have hk := cpt_intThresholdOp_arity.comp hq2.fst'.fst'
    have hshift := cpt_hofShiftCount.comp (hk.prod (hB.comp hq1.fst'))
    have hk1 := unary_add' hk (const 1)
    have hoff := unary_mul' (unary_mul' (htCur.comp hq1.fst') hshift) (unary_mul' hk1 hk1)
    have hbase := unary_to_binary.comp
      ((listGetD (encA := encUnary) (encL := encList encUnary) 0).comp (hq1.snd'.prod hq2.snd'))
    exact (hcurCond hq1.fst' hq2.snd').ite' (hbase.prod hoff) (const (0, 0))
  have hbun' := listAppend' (replicate hn (const (0, 0)))
    (mapWith hbunTabStep (id'.prod hbunBases) hzipG)
  have hacc' := listAppend' (listAppend' hacc hcolFlat) hbunFlat
  exact (hacc'.prod (hex'.prod hbun')).of_enc_eq fun ctx => by
    rw [encHofLayerState_apply]
    congr 1
    unfold hofEmitLayer
    simp only [decide_eq_true_eq, sq]
    rfl

private theorem cpt_hofEmitLayers (d : ℕ) : ∀ m : ℕ,
    ComputableInPolyTime
      (fun inp : HofLayersIn => hofEmitLayers d inp.n inp.K inp.B inp.E inp.gates inp.depthTab m)
      encHofLayersIn encHofLayerState := by
  intro m
  induction m with
  | zero =>
    have hnot : ComputableInPolyTime
        (fun inp : HofLayersIn => (List.range inp.n).map fun i => (Threshold.Op.not, [i]))
        encHofLayersIn (encList (Circuit.encGate encThresholdOp)) :=
      (map ((const Threshold.Op.not).prod (cons' unary_to_binary (const [])))).comp
        (range.comp (by polytime))
    have hex0 : ComputableInPolyTime (fun inp : HofLayersIn =>
        (List.range inp.n).map (fun i => (i, inp.n + i)) ++ List.replicate inp.gates.length (0, 0))
        encHofLayersIn (encList (encProd encNat encNat)) :=
      listAppend' (mapWith ((unary_to_binary.comp (snd encUnary encUnary)).prod
        (unary_to_binary.comp (unary_add' (fst _ _) (snd _ _)))) (by polytime)
        (range.comp (by polytime)))
        (replicate (by polytime) (const (0, 0)))
    have hbun0 : ComputableInPolyTime
        (fun inp : HofLayersIn => List.replicate (inp.n + inp.gates.length) (0, 0))
        encHofLayersIn (encList (encProd encNat encUnary)) :=
      replicate (by polytime) (const (0, 0))
    exact (hnot.prod (hex0.prod hbun0)).of_enc_eq fun _ => rfl
  | succ m ih =>
    have hKE : ComputableInPolyTime (fun inp : HofLayersIn => (inp.K, inp.E))
        encHofLayersIn (encProd encUnary encUnary) := by polytime
    have htCur := (cpt_hofLayerPrecision (d - (m + 1))).comp hKE
    have htPrev : ComputableInPolyTime (fun inp : HofLayersIn =>
        if m + 1 = 1 then 1 else hofLayerPrecision inp.K inp.E (d - m))
        encHofLayersIn encUnary := by
      by_cases h1 : m + 1 = 1 <;> simp only [h1, ↓reduceIte]
      · exact const 1
      · exact (cpt_hofLayerPrecision (d - m)).comp hKE
    have herr : ComputableInPolyTime (fun inp : HofLayersIn =>
        if m + 1 = 1 then 0 else hofLayerWeightCap inp.K inp.E (d - (m + 1)) * inp.E)
        encHofLayersIn encUnary := by
      by_cases h1 : m + 1 = 1 <;> simp only [h1, ↓reduceIte]
      · exact const 0
      · exact unary_mul' ((cpt_hofLayerWeightCap (d - (m + 1))).comp hKE) (by polytime)
    have hctx : ComputableInPolyTime (fun inp : HofLayersIn =>
        HofLayerCtx.mk inp.n inp.B inp.E (m + 1)
          (hofLayerPrecision inp.K inp.E (d - (m + 1)))
          (if m + 1 = 1 then 1 else hofLayerPrecision inp.K inp.E (d - m))
          (if m + 1 = 1 then 0 else hofLayerWeightCap inp.K inp.E (d - (m + 1)) * inp.E)
          inp.gates inp.depthTab
          (hofEmitLayers d inp.n inp.K inp.B inp.E inp.gates inp.depthTab m))
        encHofLayersIn encHofLayerCtx :=
      ((by polytime : ComputableInPolyTime HofLayersIn.n encHofLayersIn encUnary).prod
        ((by polytime : ComputableInPolyTime HofLayersIn.B encHofLayersIn encUnary).prod
        ((by polytime : ComputableInPolyTime HofLayersIn.E encHofLayersIn encUnary).prod
        ((const (m + 1)).prod
        (htCur.prod (htPrev.prod (herr.prod
        ((by polytime : ComputableInPolyTime HofLayersIn.gates encHofLayersIn _).prod
        ((by polytime : ComputableInPolyTime HofLayersIn.depthTab encHofLayersIn _).prod
          ih))))))))).of_enc_eq fun _ => rfl
    exact cpt_hofEmitLayer.comp hctx

end PolyTimeCompiler

/-- Native `MultiTapeTM` polynomial-time white-box Hofmeister weight-reduction compiler at every
fixed constant depth `d : ℕ`. -/
theorem computableInPolyTime_compileIntThrDepth (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepth d)
      (encIntThresholdCircuit 1) (encThresholdCircuit 1) := by
  open ComputableInPolyTime in
  have hac :=
    Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature) encIntThresholdOp 1
  have hn := hac.fst'; have hgates := hac.snd'.fst'; have houts := hac.snd'.snd'
  have hdt := (Circuit.computableInPolyTime_rawDepthTable (σ := IntThreshold.signature)
    encIntThresholdOp).comp (hn.prod hgates)
  have houtW := listGetD_binary (encA := encNat) 0 houts (const 0)
  have houtD := listGetD_binary (encA := encUnary) 0 hdt houtW
  have hB := cpt_hofRawMaxBitWidth.comp hgates
  have hK := cpt_hofRawMaxFanIn.comp hgates
  have hE := cpt_hofRawMaxCollision.comp (hB.prod hgates)
  have hst := (cpt_hofEmitLayers d d).comp (by polytime : ComputableInPolyTime
    (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
      HofLayersIn.mk c.fst (hofRawMaxFanIn c.snd.code.1) (hofRawMaxBitWidth c.snd.code.1)
        (hofRawMaxCollision (hofRawMaxBitWidth c.snd.code.1) c.snd.code.1) c.snd.code.1
        (Circuit.rawDepthTable (σ := IntThreshold.signature) c.fst c.snd.code.1))
    (encIntThresholdCircuit 1) encHofLayersIn)
  have hacc : ComputableInPolyTime (fun c =>
      (hofEmitLayers d c.fst (hofRawMaxFanIn c.snd.code.1) (hofRawMaxBitWidth c.snd.code.1)
        (hofRawMaxCollision (hofRawMaxBitWidth c.snd.code.1) c.snd.code.1) c.snd.code.1
        (Circuit.rawDepthTable (σ := IntThreshold.signature) c.fst c.snd.code.1) d).accGates)
      (encIntThresholdCircuit 1) (encList (Circuit.encGate encThresholdOp)) := by polytime
  have hfallback : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        ([(Threshold.Op.threshold 0 1, [])], [c.fst]))
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    (const [(Threshold.Op.threshold 0 1, [])]).prod (cons' (unary_to_binary.comp hn) (const []))
  have hwire0 : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        (([] : List (Threshold.Op × List ℕ)), [c.snd.code.2.getD 0 0]))
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    (const []).prod (cons' houtW (const []))
  have hbOut := listGetD_binary (encA := encProd encNat encUnary) (0, 0)
    (by polytime : ComputableInPolyTime (fun c =>
      (hofEmitLayers d c.fst (hofRawMaxFanIn c.snd.code.1) (hofRawMaxBitWidth c.snd.code.1)
        (hofRawMaxCollision (hofRawMaxBitWidth c.snd.code.1) c.snd.code.1) c.snd.code.1
        (Circuit.rawDepthTable (σ := IntThreshold.signature) c.fst c.snd.code.1) d).bundleTab)
      (encIntThresholdCircuit 1) (encList (encProd encNat encUnary))) houtW
  have hfinalGate := (cpt_mkThresholdOp.comp ((unary_mul' (const 2) hbOut.snd').prod
    (unary_to_binary.comp (unary_add' (unary_add' hbOut.snd' hE) (const 1))))).prod
    (cpt_hofPosLane hbOut.fst' hbOut.snd')
  have hbranchD := (listAppend' hacc (cons' hfinalGate (const []))).prod
    (cons' (unary_to_binary.comp
      (unary_add' hn ((length (enc := Circuit.encGate encThresholdOp)).comp hacc))) (const []))
  have hexOut := listGetD_binary (encA := encProd encNat encNat) (0, 0)
    (by polytime : ComputableInPolyTime (fun c =>
      (hofEmitLayers d c.fst (hofRawMaxFanIn c.snd.code.1) (hofRawMaxBitWidth c.snd.code.1)
        (hofRawMaxCollision (hofRawMaxBitWidth c.snd.code.1) c.snd.code.1) c.snd.code.1
        (Circuit.rawDepthTable (σ := IntThreshold.signature) c.fst c.snd.code.1) d).exactTab)
      (encIntThresholdCircuit 1) (encList (encProd encNat encNat))) houtW
  have hcode : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        compileIntThrCode d c.fst c.snd.code.1 c.snd.code.2)
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    ((unary_lt' (const d) houtD).ite' hfallback
      ((decide_eq' houtD (const 0)).ite'
        ((binary_lt' houtW (unary_to_binary.comp hn)).ite' hwire0 hfallback)
        ((decide_eq' houtD (const d)).ite' hbranchD
          (hacc.prod (cons' hexOut.fst' (const [])))))).of_enc_eq
      fun c => congrArg (Circuit.encCode encThresholdOp)
        (by unfold compileIntThrCode; simp [decide_eq_true_eq])
  exact (hn.prod hcode).of_enc_eq fun c => by
    rw [encThresholdCircuit, Circuit.encCircuit_apply]
    exact congrArg (encProd encUnary (Circuit.encCode encThresholdOp))
      (Prod.ext rfl (code_compileIntThrDepth d c))

/-! ### 5. Composed `Unbounded.extSignature` (`majority`) compiler -/

/-- Lowered `Unbounded.extSignature` (`majority`) Hofmeister compiler of `extMajorityCost`-depth
`≤ d + 1`. -/
@[expose] def compileIntThrDepthMajority (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  thresholdToMajoritySigma (compileIntThrDepth d c)

/-- Exact semantic correctness of `compileIntThrDepthMajority d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepthMajority {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepthMajority d c).snd.eval (Unbounded.extInterpretation majority) =
      c.snd.eval IntThreshold.interpretation :=
  (eval_thresholdToMajoritySigma (compileIntThrDepth d c)).trans (eval_compileIntThrDepth c hd)

/-- `compileIntThrDepthMajority d` achieves `extMajorityCost`-depth at most `d + 1`. -/
theorem majorityDepth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depthWith extMajorityCost ≤ d + 1 :=
  (majorityDepth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (thresholdDepth_compileIntThrDepth_le d c)

/-- `compileIntThrDepthMajority d` achieves raw depth at most `2 * (d + 2)`. -/
theorem depth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depth ≤ 2 * (d + 2) :=
  (depth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (Nat.mul_le_mul_left 2 (depth_compileIntThrDepth_le d c))

/-- Native `MultiTapeTM` polynomial-time Hofmeister compiler directly into
`Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_compileIntThrDepthMajority (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepthMajority d)
      (encIntThresholdCircuit 1) (Unbounded.encExtCircuit 1) :=
  computableInPolyTime_thresholdToMajoritySigma.comp (computableInPolyTime_compileIntThrDepth d)

end Cslib.Circuits.Boolean.WeightedThreshold
