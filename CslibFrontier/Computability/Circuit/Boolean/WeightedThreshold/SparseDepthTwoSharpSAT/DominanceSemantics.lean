/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.BentleyDominance
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT.Partition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Foundations.Data.List.Blocks
import Mathlib.Data.Nat.Choose.Bounds -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bentley Dominance Semantics and Potential Bound for Sparse Depth-Two #SAT

Implements the red-blue dominance reduction (countPartitionSharpSAT), its exact #SAT
correctness theorem countPartitionSharpSAT_eq, and the binomial (16 + 1) potential bound
(ranchPotBound_sparse_le) after [ImpagliazzoPaturiSchneider2013] (pending primary-source
verification and registry entry).

## Main definitions

* Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.countPartitionSharpSAT: outer binary
  loop summing BentleyDominance leaf counts across all 2 ^ P.freeVars.length free assignments.

## Main results

* Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.countPartitionSharpSAT_eq: exact
  model count equality with evalSparseForm.

## References

* [R. Impagliazzo, R. Paturi, S. Schneider, *A Satisfiability Algorithm for Sparse Depth Two
  Threshold Circuits*][ImpagliazzoPaturiSchneider2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo

open Turing.MultiTapeTM Cslib.Algorithms.BentleyDominance Cslib.BitString
/-! ### 1. Dominance Reduction Construction -/

/-- Signed dot product of `weights` against `bits` over variable indices `vars`. -/
@[expose] def maskDot (vars : List ℕ) (bits : List Bool) (weights : List ℤ) : ℤ :=
  ((vars.zip bits).map fun p => if p.2 then weights.getD p.1 0 else 0).sum

/-- Coordinate bound used for `coordShift` and `bCoord` in `BentleyDominance`. -/
@[expose] def maxCoordBound (P : SparsePartition) : ℕ :=
  let varSlack := P.leftVars.length + P.rightVars.length + P.freeVars.length + 1
  listMax (fun g => varSlack * (g.weights.map Int.natAbs).sum + g.bias.natAbs + 1) P.crossing

/-- Leaf accumulator bound `A` ensuring `BentleyInv.hacc` throughout all Bentley passes. -/
@[expose] def leafAccBound (P : SparsePartition) : ℕ :=
  let varSlack := P.leftVars.length + P.rightVars.length + P.freeVars.length + 1
  2 * (P.form.topBias.natAbs + 1 + varSlack * (P.form.topDirect.map Int.natAbs).sum +
    (P.form.bottomGates.map fun g => g.topW.natAbs).sum)

/-- `DomPassParams` configured for one `SparsePartition` dominance call. -/
@[expose] def domParams (P : SparsePartition) : DomPassParams :=
  let R := P.scaleS + 1 + P.crossing.length
  let mCoord := maxCoordBound P
  { topWeights := P.crossing.map BottomGate.topW
    bSub := 2 * R
    bCoord := (2 * mCoord + 1).size
    coordShift := (mCoord : ℤ) }

/-- Construct a red `DomPoint` encoding the left partial assignment `aL` given free assignment
`aF`. -/
@[expose] def redPoint (P : SparsePartition) (aF aL : List Bool) : DomPoint :=
  let coords := (P.crossing.map fun g => maskDot P.leftVars aL g.weights).reverse
  let dirAcc := maskDot P.leftVars aL P.form.topDirect + maskDot P.freeVars aF P.form.topDirect
  let leftGateAcc := (P.leftOnly.map fun g =>
    if decide (g.bias < maskDot P.leftVars aL g.weights + maskDot P.freeVars aF g.weights)
    then g.topW else 0).sum
  ⟨0, true, coords, dirAcc + leftGateAcc⟩

/-- Construct a blue `DomPoint` encoding the right partial assignment `aR` given free assignment
`aF`. -/
@[expose] def bluePoint (P : SparsePartition) (aF aR : List Bool) : DomPoint :=
  let coords := (P.crossing.map fun g =>
    (g.bias + 1 - maskDot P.freeVars aF g.weights) - maskDot P.rightVars aR g.weights).reverse
  let dirAcc := (P.form.topBias + 1) - maskDot P.rightVars aR P.form.topDirect
  let rightGateAcc := (P.rightOnly.map fun g =>
    if decide (g.bias < maskDot P.rightVars aR g.weights + maskDot P.freeVars aF g.weights)
    then g.topW else 0).sum
  ⟨0, false, coords, dirAcc - rightGateAcc⟩

/-- Initial red-blue worklist for fixed free assignment `aF`. -/
def initPoints (P : SparsePartition) (aF : List Bool) : List DomPoint :=
  (allMasks P.leftVars.length).map (redPoint P aF) ++
    (allMasks P.rightVars.length).map (bluePoint P aF)

/-- Specification equation for `initPoints`. -/
theorem initPoints_eq (P : SparsePartition) (aF : List Bool) :
    initPoints P aF =
      (allMasks P.leftVars.length).map (redPoint P aF) ++
        (allMasks P.rightVars.length).map (bluePoint P aF) := by
  dsimp only [initPoints]

/-- Leaf LSB radix-sort key: `[!isRed]` (LSB), `(A - acc).toNat` ascending (`acc` descending),
and `subId` (MSB). -/
def leafSortKey (A bAcc bSub : ℕ) (p : DomPoint) : List Bool :=
  [!p.isRed] ++ BitString.lowBits bAcc (A - p.acc).toNat ++ BitString.lowBits bSub p.subId

/-- Specification equation for `leafSortKey`. -/
theorem leafSortKey_eq (A bAcc bSub : ℕ) (p : DomPoint) :
    leafSortKey A bAcc bSub p =
      [!p.isRed] ++ BitString.lowBits bAcc (A - p.acc).toNat ++ BitString.lowBits bSub p.subId := by
  dsimp only [leafSortKey]

/-- Validated metadata bundle carried across the outer free-variable loop. -/
structure BranchMeta where
  /-- Variable and gate partition. -/
  part : SparsePartition
  /-- Dominance pass parameters derived from `part`. -/
  par : DomPassParams
  /-- Leaf accumulator magnitude bound `A`. -/
  accBound : ℕ
  /-- Crossing-gate coordinate magnitude bound. -/
  coordBound : ℕ
  /-- Number of Bentley passes `R = s + 1 + d`. -/
  rounds : ℕ
  /-- Bit-width `(2 * accBound + 1).size`. -/
  bAcc : ℕ
  deriving DecidableEq

/-- Private fallback instance for partial recursion helpers in `DominanceSemantics`. -/
private instance : Inhabited BranchMeta :=
  ⟨⟨default, default, 0, 0, 0, 0⟩⟩

/-- Multi-tape encoding of `BranchMeta` (`part`, `par`, bounds, `rounds`, `bAcc`). -/
enc_structure encBranchMeta : BranchMeta where
  part : encSparsePartition,
  par : encDomPassParams,
  accBound : encNat,
  coordBound : encNat,
  rounds : encUnary,
  bAcc : encUnary

/-- Assemble `BranchMeta` from a `SparsePartition`. -/
@[expose] def mkBranchMeta (P : SparsePartition) : BranchMeta :=
  let mCoord := maxCoordBound P
  let A := leafAccBound P
  ⟨P, domParams P, A, mCoord, P.scaleS + 1 + P.crossing.length, (2 * A + 1).size⟩

/-- Boolean validity check guaranteeing `BentleyInv` and worklist size invariants for `m`. -/
@[expose] def validBranchMeta (m : BranchMeta) : Bool :=
  decide (m.part.leftVars.length = m.part.scaleS) &&
  decide (m.part.rightVars.length = m.part.scaleS) &&
  decide (m.part.freeVars.length ≤ m.part.form.n) &&
  decide (m.par = domParams m.part) &&
  decide (m.coordBound = maxCoordBound m.part) &&
  decide (m.accBound = leafAccBound m.part) &&
  decide (m.rounds = m.part.scaleS + 1 + m.part.crossing.length) &&
  decide (m.bAcc = (2 * m.accBound + 1).size) &&
  decide ((m.part.crossing.map fun g => g.topW.natAbs).sum +
    (m.part.leftOnly.map fun g => g.topW.natAbs).sum +
    (m.part.rightOnly.map fun g => g.topW.natAbs).sum ≤
    (m.part.form.bottomGates.map fun g => g.topW.natAbs).sum)

/-- Inner Bentley dominance worklist reduction for one free-variable index `idx`. -/
def runBentleyBranch (m : BranchMeta) (idx : ℕ) : List DomPoint :=
  let count := if validBranchMeta m then m.rounds else 0
  let init := if validBranchMeta m then
    (m.par, initPoints m.part (BitString.lowBits m.part.freeVars.length idx)) else (default, [])
  ((fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[count] init).2

/-- Specification equation for `runBentleyBranch`. -/
theorem runBentleyBranch_eq (m : BranchMeta) (idx : ℕ) :
    runBentleyBranch m idx =
      let count := if validBranchMeta m then m.rounds else 0
      let init := if validBranchMeta m then
        (m.par, initPoints m.part (BitString.lowBits m.part.freeVars.length idx))
      else (default, [])
      ((fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[count] init).2 := by
  dsimp only [runBentleyBranch]

/-- `runBentleyBranch m idx` returns `[]` when `validBranchMeta m = false`. -/
theorem runBentleyBranch_of_neg {m : BranchMeta} (hm : validBranchMeta m = false) (idx : ℕ) :
    runBentleyBranch m idx = [] := by
  simp [runBentleyBranch, hm]

/-- Count satisfying `(aL, aR)` pairs for free-variable assignment index `idx`. -/
def countBranch (m : BranchMeta) (idx : ℕ) : ℕ :=
  let ptsR := runBentleyBranch m idx
  let keyed := ptsR.map fun p => (leafSortKey m.accBound m.bAcc m.par.bSub p, p)
  let sorted := radixSortLSB (1 + m.bAcc + m.par.bSub) keyed
  countLeafSorted (sorted.map Prod.snd)

/-- Specification equation for `countBranch`. -/
theorem countBranch_eq (m : BranchMeta) (idx : ℕ) :
    countBranch m idx =
      let ptsR := runBentleyBranch m idx
      let keyed := ptsR.map fun p => (leafSortKey m.accBound m.bAcc m.par.bSub p, p)
      let sorted := radixSortLSB (1 + m.bAcc + m.par.bSub) keyed
      countLeafSorted (sorted.map Prod.snd) := by
  dsimp only [countBranch]

/-- Sum `countBranch` over all `2 ^ P.freeVars.length` free-variable assignments. -/
def countPartitionSharpSAT (P : SparsePartition) : ℕ :=
  let m := mkBranchMeta P
  ((List.range (2 ^ P.freeVars.length)).map (countBranch m)).sum

/-- Specification equation for `countPartitionSharpSAT` in terms of `countBranch`. -/
theorem countPartitionSharpSAT_eq_sum (P : SparsePartition) :
    countPartitionSharpSAT P =
      ((List.range (2 ^ P.freeVars.length)).map (countBranch (mkBranchMeta P))).sum := by
  dsimp only [countPartitionSharpSAT]

/-- Total potential bound for `m : BranchMeta`, equal to `totalPot 1 pts0` when valid. -/
@[expose] def branchPotBound (m : BranchMeta) : ℕ :=
  if validBranchMeta m then
    potFactor (m.part.scaleS + 1) m.part.crossing.length * 2 ^ (m.part.scaleS + 1)
  else 1

/-! ### 2. Exact `#SAT` Semantics via `BentleyDominance` -/

private def combineAssign (P : SparsePartition) (aL aR aF : List Bool) (v : ℕ) : Bool :=
  (P.leftVars.zip aL ++ P.rightVars.zip aR ++ P.freeVars.zip aF).foldl
    (fun acc p => if p.1 == v then p.2 else acc) false

private theorem foldl_lookup_nodup (pairs : List (ℕ × Bool)) (hnd : (pairs.map Prod.fst).Nodup)
    (init : Bool) {v : ℕ} {b : Bool} (hmem : (v, b) ∈ pairs) :
    pairs.foldl (fun acc p => if p.1 == v then p.2 else acc) init = b := by
  induction pairs generalizing init with
  | nil => simp at hmem
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hqs
    · simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte]
      have hmiss : ∀ r ∈ qs, r.1 ≠ v := fun r hr heq =>
        hnd.1 (List.mem_map.mpr ⟨r, hr, heq⟩)
      clear ih hnd hmem
      induction qs with
      | nil => rfl
      | cons r rs ihr =>
        have hne : (r.1 == v) = false := beq_false_of_ne (hmiss r (List.mem_cons_self ..))
        simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte]
        exact ihr fun x hx => hmiss x (List.mem_cons_of_mem _ hx)
    · have hne : q.1 ≠ v := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(v, b), hqs, rfl⟩)
      simp only [List.foldl_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 _ hqs

private theorem maskDot_eq_sum_pairs (vars : List ℕ) (bits : List Bool) (w : List ℤ)
    (hlen : bits.length = vars.length) (f : ℕ → Bool)
    (hf : ∀ i : ℕ, (hi : i < vars.length) → f vars[i] = bits[i]'(by omega)) :
    maskDot vars bits w =
      (vars.map fun v => w.getD v 0 * ((f v).toNat : ℤ)).sum := by
  dsimp only [maskDot]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  simp only [List.length_map, List.length_zip, hlen, min_self] at hi
  simp only [List.getElem_map, List.getElem_zip]
  rw [hf i hi]
  cases bits[i]'(by omega) <;> simp

private theorem combineAssign_eval (P : SparsePartition) (aL aR aF : List Bool)
    (hnd : (P.leftVars ++ P.rightVars ++ P.freeVars).Nodup)
    (hL : aL.length = P.leftVars.length) (hR : aR.length = P.rightVars.length)
    (hF : aF.length = P.freeVars.length) :
    (∀ i (hi : i < P.leftVars.length),
      combineAssign P aL aR aF P.leftVars[i] = aL[i]'(by omega)) ∧
    (∀ i (hi : i < P.rightVars.length),
      combineAssign P aL aR aF P.rightVars[i] = aR[i]'(by omega)) ∧
    (∀ i (hi : i < P.freeVars.length),
      combineAssign P aL aR aF P.freeVars[i] = aF[i]'(by omega)) := by
  let pairs := P.leftVars.zip aL ++ P.rightVars.zip aR ++ P.freeVars.zip aF
  have hfst : pairs.map Prod.fst = P.leftVars ++ P.rightVars ++ P.freeVars := by
    simp only [pairs, List.map_append, List.map_fst_zip (by omega : P.leftVars.length ≤ aL.length),
      List.map_fst_zip (by omega : P.rightVars.length ≤ aR.length),
      List.map_fst_zip (by omega : P.freeVars.length ≤ aF.length)]
  have hnd_p : (pairs.map Prod.fst).Nodup := hfst ▸ hnd
  refine ⟨fun i hi => foldl_lookup_nodup pairs hnd_p false ?_,
    fun i hi => foldl_lookup_nodup pairs hnd_p false ?_,
    fun i hi => foldl_lookup_nodup pairs hnd_p false ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_iff_getElem.mpr ⟨i, by simp [hL, hi], by simp [List.getElem_zip]⟩))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_iff_getElem.mpr ⟨i, by simp [hR, hi], by simp [List.getElem_zip]⟩))
  · exact List.mem_append_right _
      (List.mem_iff_getElem.mpr ⟨i, by simp [hF, hi], by simp [List.getElem_zip]⟩)

private theorem sum_fin_eq_three_maskDots (P : SparsePartition) (aL aR aF : List Bool)
    (hperm : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range P.form.n))
    (hL : aL.length = P.leftVars.length) (hR : aR.length = P.rightVars.length)
    (hF : aF.length = P.freeVars.length) (w : List ℤ) :
    (∑ i : Fin P.form.n, w.getD i.val 0 * ((combineAssign P aL aR aF i.val).toNat : ℤ)) =
      maskDot P.leftVars aL w + maskDot P.rightVars aR w + maskDot P.freeVars aF w := by
  have hnd : (P.leftVars ++ P.rightVars ++ P.freeVars).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hca := combineAssign_eval P aL aR aF hnd hL hR hF
  rw [maskDot_eq_sum_pairs P.leftVars aL w hL _ hca.1,
    maskDot_eq_sum_pairs P.rightVars aR w hR _ hca.2.1,
    maskDot_eq_sum_pairs P.freeVars aF w hF _ hca.2.2,
    ← List.sum_append, ← List.map_append, ← List.sum_append, ← List.map_append,
    (hperm.map fun v => w.getD v 0 * ((combineAssign P aL aR aF v).toNat : ℤ)).sum_eq,
    ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  simp [List.getElem_map, List.getElem_range, List.getElem_ofFn]

private theorem maskDot_zero_of_all_zero (vars : List ℕ) (bits : List Bool) (w : List ℤ)
    (hz : ∀ v ∈ vars, w.getD v 0 = 0) : maskDot vars bits w = 0 := by
  dsimp only [maskDot]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  have hp1 := hz p.1 (List.of_mem_zip hp).1
  cases p.2
  · simp
  · simp only [↓reduceIte]; exact hp1

private theorem domScore_initPoints_eq (P : SparsePartition) (aF aL aR : List Bool)
    (hpermV : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range P.form.n))
    (hL : aL.length = P.leftVars.length) (hR : aR.length = P.rightVars.length)
    (hF : aF.length = P.freeVars.length) :
    let x : Fin P.form.n → Bool := fun i => combineAssign P aL aR aF i.val
    domScore (domParams P).topWeights (redPoint P aF aL).coords (bluePoint P aF aR).coords =
      (P.crossing.map fun g => if evalBottomGate g x then g.topW else 0).sum := by
  intro x
  have hxsum (w : List ℤ) := sum_fin_eq_three_maskDots P aL aR aF hpermV hL hR hF w
  simp only [domParams, redPoint, bluePoint, domScore_reverse_map, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [List.length_ofFn] at hk
  have htop : (P.crossing.map BottomGate.topW).getD k 0 = P.crossing[k].topW := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
      Option.map_some, Option.getD_some]
  simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem, htop]
  have hg : P.crossing[k].bias + 1 - maskDot P.freeVars aF P.crossing[k].weights -
      maskDot P.rightVars aR P.crossing[k].weights ≤
      maskDot P.leftVars aL P.crossing[k].weights ↔
      evalBottomGate P.crossing[k] x = true := by
    simp only [evalBottomGate, decide_eq_true_eq, x, hxsum P.crossing[k].weights]; omega
  by_cases h1 : P.crossing[k].bias + 1 - maskDot P.freeVars aF P.crossing[k].weights -
      maskDot P.rightVars aR P.crossing[k].weights ≤
      maskDot P.leftVars aL P.crossing[k].weights
  · simp only [h1, ↓reduceIte, hg.mp h1]
  · have h2 : ¬ (evalBottomGate P.crossing[k] x = true) := fun h => h1 (hg.mpr h)
    simp only [h1, ↓reduceIte, h2, Bool.false_eq_true]

private theorem domPairMatch_init_iff (P : SparsePartition) (aF aL aR : List Bool)
    (hpermV : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range P.form.n))
    (hpermG : (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm P.form.bottomGates)
    (hLonly : ∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0)
    (hRonly : ∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0)
    (hL : aL.length = P.leftVars.length) (hR : aR.length = P.rightVars.length)
    (hF : aF.length = P.freeVars.length) :
    domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r))
      (redPoint P aF aL) (bluePoint P aF aR) =
      evalSparseForm P.form fun i => combineAssign P aL aR aF i.val := by
  let x : Fin P.form.n → Bool := fun i => combineAssign P aL aR aF i.val
  have hxsum (w : List ℤ) := sum_fin_eq_three_maskDots P aL aR aF hpermV hL hR hF w
  have hlacc : (redPoint P aF aL).acc =
      maskDot P.leftVars aL P.form.topDirect + maskDot P.freeVars aF P.form.topDirect +
        (P.leftOnly.map fun g => if evalBottomGate g x then g.topW else 0).sum := by
    simp only [redPoint]
    congr 1; congr 1; refine List.map_congr_left fun g hg => ?_
    simp only [evalBottomGate, x, hxsum g.weights,
      maskDot_zero_of_all_zero _ _ _ (hLonly g hg), add_zero]
  have hracc : (bluePoint P aF aR).acc =
      (P.form.topBias + 1) - maskDot P.rightVars aR P.form.topDirect -
        (P.rightOnly.map fun g => if evalBottomGate g x then g.topW else 0).sum := by
    simp only [bluePoint]
    congr 1; congr 1; refine List.map_congr_left fun g hg => ?_
    simp only [evalBottomGate, x, hxsum g.weights,
      maskDot_zero_of_all_zero _ _ _ (hRonly g hg), zero_add]
  have hsumG : (P.crossing.map fun g => if evalBottomGate g x then g.topW else 0).sum +
      (P.leftOnly.map fun g => if evalBottomGate g x then g.topW else 0).sum +
      (P.rightOnly.map fun g => if evalBottomGate g x then g.topW else 0).sum =
      (P.form.bottomGates.map fun g => if evalBottomGate g x then g.topW else 0).sum := by
    rw [← List.sum_append, ← List.map_append, ← List.sum_append, ← List.map_append]
    exact (hpermG.map _).sum_eq
  rw [domPairMatch]
  have hhdr : (decide ((redPoint P aF aL).subId = (bluePoint P aF aR).subId) &&
      (redPoint P aF aL).isRed && !(bluePoint P aF aR).isRed) = true := rfl
  rw [hhdr, Bool.true_and, domScore_initPoints_eq P aF aL aR hpermV hL hR hF, hlacc, hracc,
    evalSparseForm, hxsum P.form.topDirect, ← hsumG, Bool.eq_iff_iff]
  dsimp only [x] at hsumG ⊢
  simp only [decide_eq_true_eq]
  omega

private theorem domPairCount_reds_blues (P : SparsePartition) (aF : List Bool) :
    let reds := (allMasks P.leftVars.length).map (redPoint P aF)
    let blues := (allMasks P.rightVars.length).map (bluePoint P aF)
    domPairCount (domParams P).topWeights (fun r b => decide (b ≤ r)) (initPoints P aF) =
      (reds.map fun r => (blues.map fun b =>
        if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum).sum := by
  intro reds blues
  have hred_t : ∀ p ∈ reds, p.isRed = true := fun p hp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hblue_f : ∀ p ∈ blues, p.isRed = false := fun p hp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hzero_b (r : DomPoint) (hr : r ∈ blues) (l : List DomPoint) :
      (l.map fun b => if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; simp [domPairMatch, hblue_f r hr]
  have hzero_r (r : DomPoint) :
      (reds.map fun b => if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy; simp [domPairMatch, hred_t b hb]
  simp only [domPairCount, initPoints, List.map_append, List.sum_append]
  have h1 : (blues.map fun r =>
      (reds.map fun b => if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum +
      (blues.map fun b => if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy; rw [hzero_r r, hzero_b r hr blues]; rfl
  have h2 : (reds.map fun r =>
      (reds.map fun b => if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum +
      (blues.map fun b => if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum).sum =
      (reds.map fun r => (blues.map fun b =>
        if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b
        then 1 else 0).sum).sum := by
    congr 1; refine List.map_congr_left fun r _ => by rw [hzero_r r, zero_add]
  rw [h1, add_zero, h2]

private theorem domPairCount_initPoints (P : SparsePartition) (aF : List Bool)
    (hpermV : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range P.form.n))
    (hpermG : (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm P.form.bottomGates)
    (hLonly : ∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0)
    (hRonly : ∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0)
    (hF : aF.length = P.freeVars.length) :
    domPairCount (domParams P).topWeights (fun r b => decide (b ≤ r)) (initPoints P aF) =
      ∑ kL : Fin (2 ^ P.leftVars.length), ∑ kR : Fin (2 ^ P.rightVars.length),
        if evalSparseForm P.form (fun i => combineAssign P
          (BitString.lowBits P.leftVars.length kL.val)
          (BitString.lowBits P.rightVars.length kR.val) aF i.val)
        then 1 else 0 := by
  rw [domPairCount_reds_blues]
  simp only [allMasks_eq, List.map_map, ← List.sum_ofFn]
  congr 1; refine List.ext_getElem (by simp) fun kL hkL _ => ?_
  simp only [List.length_map, List.length_range] at hkL
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
  congr 1; refine List.ext_getElem (by simp) fun kR hkR _ => ?_
  simp only [List.length_map, List.length_range] at hkR
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
  simp only [domPairMatch_init_iff P aF _ _ hpermV hpermG hLonly hRonly
    (length_lowBits _ _) (length_lowBits _ _) hF]

private theorem domPairCount_initPoints_le (P : SparsePartition) (aF : List Bool) :
    domPairCount (domParams P).topWeights (fun r b => decide (b ≤ r)) (initPoints P aF) ≤
      2 ^ (P.leftVars.length + P.rightVars.length) := by
  rw [domPairCount_reds_blues]
  let reds := (allMasks P.leftVars.length).map (redPoint P aF)
  let blues := (allMasks P.rightVars.length).map (bluePoint P aF)
  have hrow : ∀ r ∈ reds, (blues.map fun b =>
      if domPairMatch (domParams P).topWeights (fun r b => decide (b ≤ r)) r b then 1 else 0).sum ≤
      blues.length := fun r _ =>
    calc _ ≤ (blues.map fun _ => 1).sum := List.sum_le_sum fun b _ => by split_ifs <;> omega
      _ = blues.length := by simp
  calc _ ≤ (reds.map fun _ => blues.length).sum := List.sum_le_sum hrow
    _ = reds.length * blues.length := by simp
    _ = 2 ^ (P.leftVars.length + P.rightVars.length) := by
        simp [reds, blues, length_allMasks, pow_add]

private theorem maskDot_natAbs_le (vars : List ℕ) (bits : List Bool) (w : List ℤ) :
    (maskDot vars bits w).natAbs ≤ vars.length * (w.map Int.natAbs).sum := by
  dsimp only [maskDot]
  have hsum_abs (l : List ℤ) : l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  have h1 := hsum_abs ((vars.zip bits).map fun p : ℕ × Bool => if p.2 then w.getD p.1 0 else 0)
  have h2 : (((vars.zip bits).map fun p : ℕ × Bool => if p.2 then w.getD p.1 0 else 0).map
      Int.natAbs).sum ≤ (vars.zip bits).length * (w.map Int.natAbs).sum := by
    have : (vars.zip bits).length * (w.map Int.natAbs).sum =
        ((vars.zip bits).map fun _ => (w.map Int.natAbs).sum).sum := by simp
    rw [this, List.map_map]
    refine List.sum_le_sum fun p _ => ?_
    rcases p with ⟨v, b⟩
    cases b
    · simp only [Function.comp_apply]
      rw [ite_eq_right Bool.false_ne_true]; simp only [Int.natAbs_zero, Nat.zero_le]
    · simp only [Function.comp_apply, ↓reduceIte]
      by_cases hp1 : v < w.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1, Option.getD_some]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hp1, rfl⟩)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ v)]
  exact h1.trans (h2.trans
    (Nat.mul_le_mul_right _ (List.length_zip.trans_le (Nat.min_le_left _ _))))

private theorem sum_map_if_natAbs_le {α : Type*} (l : List α) (f : α → Bool) (w : α → ℤ) :
    ((l.map fun a => if f a then w a else 0).sum).natAbs ≤ (l.map fun a => (w a).natAbs).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    cases f a <;> simp

private theorem validBranchMeta_hcoord (m : BranchMeta) (hm : validBranchMeta m = true)
    (aF : List Bool) :
    ∀ p ∈ initPoints m.part aF, ∀ c ∈ p.coords,
      0 ≤ c + m.par.coordShift ∧ (c + m.par.coordShift).toNat < 2 ^ m.par.bCoord := by
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpar⟩, hmCoord⟩, _⟩, _⟩, _⟩, _⟩
  intro p hp c hc
  have hcoord_le : c.natAbs ≤ m.coordBound := by
    simp only [initPoints, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨aL, _, rfl⟩ | ⟨aR, _, rfl⟩
    · simp only [redPoint, List.mem_reverse, List.mem_map] at hc
      obtain ⟨g, hg, rfl⟩ := hc
      have hmd := maskDot_natAbs_le m.part.leftVars aL g.weights
      have hmax := le_listMax (f := fun g =>
        (m.part.leftVars.length + m.part.rightVars.length + m.part.freeVars.length + 1) *
          (g.weights.map Int.natAbs).sum + g.bias.natAbs + 1) hg
      have hmul := Nat.mul_le_mul_right (g.weights.map Int.natAbs).sum (by omega :
        m.part.leftVars.length ≤
          m.part.leftVars.length + m.part.rightVars.length + m.part.freeVars.length + 1)
      rw [hmCoord]; dsimp only [maxCoordBound]; omega
    · simp only [bluePoint, List.mem_reverse, List.mem_map] at hc
      obtain ⟨g, hg, rfl⟩ := hc
      have hmd1 := maskDot_natAbs_le m.part.freeVars aF g.weights
      have hmd2 := maskDot_natAbs_le m.part.rightVars aR g.weights
      have hmax := le_listMax (f := fun g =>
        (m.part.leftVars.length + m.part.rightVars.length + m.part.freeVars.length + 1) *
          (g.weights.map Int.natAbs).sum + g.bias.natAbs + 1) hg
      have hmul := Nat.mul_le_mul_right (g.weights.map Int.natAbs).sum (by omega :
        m.part.freeVars.length + m.part.rightVars.length ≤
          m.part.leftVars.length + m.part.rightVars.length + m.part.freeVars.length + 1)
      rw [add_mul] at hmul
      have hs1 := Int.natAbs_sub_le
        (g.bias + 1 - maskDot m.part.freeVars aF g.weights) (maskDot m.part.rightVars aR g.weights)
      have hs2 := Int.natAbs_sub_le (g.bias + 1) (maskDot m.part.freeVars aF g.weights)
      rw [hmCoord]; dsimp only [maxCoordBound]; omega
  rw [hpar]; dsimp only [domParams]; rw [← hmCoord]
  exact ⟨by omega, lt_of_le_of_lt (by omega : (c + (m.coordBound : ℤ)).toNat ≤ 2 * m.coordBound)
    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_size_self (2 * m.coordBound + 1)))⟩

private theorem validBranchMeta_hacc_red (P : SparsePartition) (aF aL : List Bool)
    (hWsum : (P.crossing.map fun g => g.topW.natAbs).sum +
      (P.leftOnly.map fun g => g.topW.natAbs).sum +
      (P.rightOnly.map fun g => g.topW.natAbs).sum ≤
      (P.form.bottomGates.map fun g => g.topW.natAbs).sum) :
    (redPoint P aF aL).acc.natAbs + (P.crossing.map fun g => g.topW.natAbs).sum ≤
      leafAccBound P := by
  simp only [redPoint]
  have hd1 := maskDot_natAbs_le P.leftVars aL P.form.topDirect
  have hd2 := maskDot_natAbs_le P.freeVars aF P.form.topDirect
  have hg := sum_map_if_natAbs_le P.leftOnly
    (fun g => decide (g.bias < maskDot P.leftVars aL g.weights +
      maskDot P.freeVars aF g.weights)) BottomGate.topW
  have hd12 : (maskDot P.leftVars aL P.form.topDirect +
      maskDot P.freeVars aF P.form.topDirect).natAbs ≤
      (P.leftVars.length + P.freeVars.length) * (P.form.topDirect.map Int.natAbs).sum :=
    (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hd1 hd2).trans_eq (Nat.add_mul _ _ _).symm)
  have hsub1 : (maskDot P.leftVars aL P.form.topDirect +
      maskDot P.freeVars aF P.form.topDirect +
      (P.leftOnly.map fun g => if decide (g.bias <
        maskDot P.leftVars aL g.weights + maskDot P.freeVars aF g.weights)
        then g.topW else 0).sum).natAbs ≤
      (P.leftVars.length + P.freeVars.length) * (P.form.topDirect.map Int.natAbs).sum +
      (P.leftOnly.map fun g => g.topW.natAbs).sum :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add hd12 hg)
  have hmul_w : (P.leftVars.length + P.freeVars.length) * (P.form.topDirect.map Int.natAbs).sum ≤
      (P.leftVars.length + P.rightVars.length + P.freeVars.length + 1) *
        (P.form.topDirect.map Int.natAbs).sum :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [leafAccBound]; omega

private theorem validBranchMeta_hacc_blue (P : SparsePartition) (aF aR : List Bool)
    (hWsum : (P.crossing.map fun g => g.topW.natAbs).sum +
      (P.leftOnly.map fun g => g.topW.natAbs).sum +
      (P.rightOnly.map fun g => g.topW.natAbs).sum ≤
      (P.form.bottomGates.map fun g => g.topW.natAbs).sum) :
    (bluePoint P aF aR).acc.natAbs + (P.crossing.map fun g => g.topW.natAbs).sum ≤
      leafAccBound P := by
  simp only [bluePoint]
  have hd := maskDot_natAbs_le P.rightVars aR P.form.topDirect
  have hg := sum_map_if_natAbs_le P.rightOnly
    (fun g => decide (g.bias < maskDot P.rightVars aR g.weights +
      maskDot P.freeVars aF g.weights)) BottomGate.topW
  have hbias : (P.form.topBias + 1 - maskDot P.rightVars aR P.form.topDirect).natAbs ≤
      P.form.topBias.natAbs + 1 + P.rightVars.length * (P.form.topDirect.map Int.natAbs).sum :=
    (Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add ((Int.natAbs_add_le P.form.topBias 1).trans (by omega)) hd)
  have hsub1 : (P.form.topBias + 1 - maskDot P.rightVars aR P.form.topDirect -
      (P.rightOnly.map fun g => if decide (g.bias <
        maskDot P.rightVars aR g.weights + maskDot P.freeVars aF g.weights)
        then g.topW else 0).sum).natAbs ≤
      P.form.topBias.natAbs + 1 + P.rightVars.length * (P.form.topDirect.map Int.natAbs).sum +
        (P.rightOnly.map fun g => g.topW.natAbs).sum :=
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hbias hg)
  have hmul_w : P.rightVars.length * (P.form.topDirect.map Int.natAbs).sum ≤
      (P.leftVars.length + P.rightVars.length + P.freeVars.length + 1) *
        (P.form.topDirect.map Int.natAbs).sum :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [leafAccBound]; omega

private theorem validBranchMeta_hacc (m : BranchMeta) (hm : validBranchMeta m = true)
    (aF : List Bool) :
    ∀ p ∈ initPoints m.part aF,
      p.acc.natAbs + ((m.par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ m.accBound := by
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpar⟩, _⟩, hmAcc⟩, _⟩, _⟩, hWsum⟩
  intro p hp
  have htw : ((m.par.topWeights.take p.coords.length).map Int.natAbs).sum ≤
      (m.part.crossing.map fun g => g.topW.natAbs).sum := by
    rw [hpar]; dsimp only [domParams]
    have htake : ∀ (l : List BottomGate) (n : ℕ),
        ((l.map BottomGate.topW).take n).map Int.natAbs =
        (l.take n).map fun g => g.topW.natAbs := fun l n => by
      induction l generalizing n with
      | nil => simp
      | cons _ _ ih => cases n <;> simp [ih]
    rw [htake]
    exact List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) fun _ _ => Nat.zero_le _
  have hacc_le : p.acc.natAbs + (m.part.crossing.map fun g => g.topW.natAbs).sum ≤ m.accBound := by
    simp only [initPoints, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨aL, _, rfl⟩ | ⟨aR, _, rfl⟩
    · rw [hmAcc]; exact validBranchMeta_hacc_red m.part aF aL hWsum
    · rw [hmAcc]; exact validBranchMeta_hacc_blue m.part aF aR hWsum
  exact (Nat.add_le_add_left htw _).trans hacc_le

/-- Initial `BentleyInv` invariants and `bSub` bound for any valid `m : BranchMeta`. -/
theorem validBranchMeta_bentleyInv (m : BranchMeta) (hm : validBranchMeta m = true)
    (aF : List Bool) :
    let pts0 := initPoints m.part aF
    4 ^ (m.rounds - 1) ≤ 2 ^ m.par.bSub ∧
    BentleyInv m.par m.rounds m.accBound m.part.crossing.length 0 pts0 := by
  have hm' := hm
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm'
  rcases hm' with ⟨⟨⟨⟨⟨⟨⟨⟨hsL, hsR⟩, _⟩, hpar⟩, _⟩, _⟩, hR⟩, _⟩, _⟩
  have hbSub : 4 ^ (m.rounds - 1) ≤ 2 ^ m.par.bSub := by
    rw [hpar]; dsimp only [domParams]
    calc 4 ^ (m.rounds - 1) ≤ 4 ^ m.rounds := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      _ = (2 ^ 2) ^ m.rounds := by rw [show (4 : ℕ) = 2 ^ 2 by decide]
      _ = 2 ^ (2 * m.rounds) := by rw [← Nat.pow_mul]
      _ = 2 ^ (2 * (m.part.scaleS + 1 + m.part.crossing.length)) := by rw [hR]
  refine ⟨hbSub, fun p hp => ?_, fun p hp => ?_, validBranchMeta_hcoord m hm aF,
    validBranchMeta_hacc m hm aF, fun p hp q hq _ => ?_, fun id hid p hp => ?_⟩
  · simp only [initPoints, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [redPoint, bluePoint]
  · simp only [initPoints, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [redPoint, bluePoint]
  · simp only [initPoints, List.mem_append, List.mem_map] at hp hq
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [redPoint, bluePoint]
  · have hG : (initPoints m.part aF).filter (fun p => p.subId == id) = initPoints m.part aF := by
      have hid0 : id = 0 := by simpa using hid
      subst hid0
      refine List.filter_eq_self.mpr fun q hq => ?_
      simp only [initPoints, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [redPoint, bluePoint]
    rw [hG] at hp ⊢; right
    have hlenG : (initPoints m.part aF).length = 2 ^ (m.part.scaleS + 1) := by
      simp only [initPoints, List.length_append, List.length_map, length_allMasks, hsL, hsR,
        pow_succ']; ring
    have hclog : Nat.clog 2 (initPoints m.part aF).length ≤ m.part.scaleS + 1 :=
      hlenG ▸ (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    have hcLen : p.coords.length = m.part.crossing.length := by
      simp only [initPoints, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [redPoint, bluePoint]
    rw [hcLen, hR]; omega

private theorem evalBits_leafSortKey (m : BranchMeta) (hm : validBranchMeta m = true)
    (ptsR : List DomPoint) (hinvR : BentleyInv m.par m.rounds m.accBound m.part.crossing.length
      m.rounds ptsR) (p : DomPoint) (hp : p ∈ ptsR) :
    evalBits (1 + m.bAcc + m.par.bSub) (leafSortKey m.accBound m.bAcc m.par.bSub p) =
      ((!p.isRed).toNat + 2 * (m.accBound - p.acc).toNat) + 2 ^ (1 + m.bAcc) * p.subId := by
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpar⟩, _⟩, _⟩, hR⟩, hbAcc⟩, _⟩
  have hbSub_eq : m.par.bSub = 2 * m.rounds := by rw [hpar]; simp only [domParams, ← hR]
  have h4pow : 4 ^ m.rounds = 2 ^ m.par.bSub := by rw [hbSub_eq, Nat.pow_mul]
  have hacc_p := hinvR.hacc p hp
  have hacc_lt : (m.accBound - p.acc).toNat < 2 ^ m.bAcc :=
    lt_of_le_of_lt (by omega) (hbAcc ▸ Nat.lt_size_self _)
  have hsub_lt : p.subId < 2 ^ m.par.bSub := h4pow ▸ hinvR.hsub p hp
  have hlen1 : ([!p.isRed] ++ BitString.lowBits m.bAcc (m.accBound - p.acc).toNat).length =
      1 + m.bAcc := by
    simp only [List.length_append, List.length_singleton, length_lowBits]
  dsimp only [leafSortKey]
  rw [evalBits_append m.par.bSub hlen1, evalBits_lowBits _ _ hsub_lt,
    evalBits_append m.bAcc (by simp : ([!p.isRed] : List Bool).length = 1),
    evalBits_lowBits _ _ hacc_lt]
  congr 1; cases p.isRed <;> simp [evalBits]

private theorem leaf_radixSort_flat (m : BranchMeta) (hm : validBranchMeta m = true)
    (ptsR : List DomPoint) (hinvR : BentleyInv m.par m.rounds m.accBound m.part.crossing.length
      m.rounds ptsR) :
    let grp : ℕ → List DomPoint := fun id =>
      (List.range (2 ^ (1 + m.bAcc))).flatMap fun k =>
        ptsR.filter fun p => p.subId == id &&
          decide ((!p.isRed).toNat + 2 * (m.accBound - p.acc).toNat == k)
    let sorted := radixSortLSB (1 + m.bAcc + m.par.bSub)
      (ptsR.map fun p => (leafSortKey m.accBound m.bAcc m.par.bSub p, p))
    sorted.map Prod.snd = (List.range (4 ^ m.rounds)).flatMap grp := by
  intro grp sorted
  have hm' := hm
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm'
  rcases hm' with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpar⟩, _⟩, _⟩, hR⟩, hbAcc⟩, _⟩
  have hbSub_eq : m.par.bSub = 2 * m.rounds := by rw [hpar]; simp only [domParams, ← hR]
  have h4pow : 4 ^ m.rounds = 2 ^ m.par.bSub := by rw [hbSub_eq, Nat.pow_mul]
  dsimp only [sorted]
  have hpow_split : 2 ^ (1 + m.bAcc + m.par.bSub) = 2 ^ m.par.bSub * 2 ^ (1 + m.bAcc) := by
    rw [Nat.add_comm (1 + m.bAcc) m.par.bSub, pow_add]
  rw [radixSortLSB_eq, List.map_flatMap, h4pow, hpow_split, ← List.flatMap_range_mul,
    List.flatMap_assoc]
  refine List.flatMap_congr fun id _ => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  have hk_lt : k < 2 ^ (1 + m.bAcc) := List.mem_range.mp hk
  rw [List.filter_map, List.map_map]
  simp only [Function.comp_def, List.map_id']
  refine List.filter_congr fun p hp => ?_
  rw [evalBits_leafSortKey m hm ptsR hinvR p hp]
  have hlt_low : (!p.isRed).toNat + 2 * (m.accBound - p.acc).toNat < 2 ^ (1 + m.bAcc) := by
    have hacc_p := hinvR.hacc p hp
    have hacc_lt : (m.accBound - p.acc).toNat < 2 ^ m.bAcc :=
      lt_of_le_of_lt (by omega) (hbAcc ▸ Nat.lt_size_self _)
    have hbit : (!p.isRed).toNat ≤ 1 := by cases p.isRed <;> decide
    rw [pow_add, pow_one]
    calc (!p.isRed).toNat + 2 * (m.accBound - p.acc).toNat
        ≤ 1 + 2 * (m.accBound - p.acc).toNat := Nat.add_le_add_right hbit _
      _ < (1 + 2 * (m.accBound - p.acc).toNat) + 1 := Nat.lt_succ_self _
      _ = 2 * ((m.accBound - p.acc).toNat + 1) := by ring
      _ ≤ 2 * 2 ^ m.bAcc := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hacc_lt)
  have hiff : (!p.isRed).toNat + 2 * (m.accBound - p.acc).toNat + 2 ^ (1 + m.bAcc) * p.subId =
      id * 2 ^ (1 + m.bAcc) + k ↔
      p.subId = id ∧ (!p.isRed).toNat + 2 * (m.accBound - p.acc).toNat = k := by
    constructor
    · intro heq
      have hq := congrArg (· / 2 ^ (1 + m.bAcc)) heq
      have hr := congrArg (· % 2 ^ (1 + m.bAcc)) heq
      rw [Nat.mul_comm (2 ^ (1 + m.bAcc)) p.subId, Nat.add_comm (id * 2 ^ (1 + m.bAcc)) k,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt_low, zero_add,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hk_lt, zero_add] at hq
      rw [Nat.mul_comm (2 ^ (1 + m.bAcc)) p.subId, Nat.add_comm (id * 2 ^ (1 + m.bAcc)) k,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_low,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_lt] at hr
      exact ⟨hq, hr⟩
    · rintro ⟨rfl, rfl⟩; ring
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact hiff

private theorem leaf_radixSort_grp_mono (m : BranchMeta)
    (ptsR : List DomPoint) (hinvR : BentleyInv m.par m.rounds m.accBound m.part.crossing.length
      m.rounds ptsR) (id : ℕ) :
    let grp : ℕ → List DomPoint := fun id =>
      (List.range (2 ^ (1 + m.bAcc))).flatMap fun k =>
        ptsR.filter fun p => p.subId == id &&
          decide ((!p.isRed).toNat + 2 * ((m.accBound : ℤ) - p.acc).toNat == k)
    ∀ i j (hi : i < (grp id).length) (hj : j < (grp id).length),
      (grp id)[i].isRed = true → (grp id)[j].isRed = false →
      (i < j ↔ decide ((grp id)[j].acc ≤ (grp id)[i].acc) = true) := by
  intro grp i j hi hj hri hbj
  have hkey_mono {a b : ℕ} (hab : a ≤ b) (hb : b < (grp id).length) :
      (!(grp id)[a].isRed).toNat + 2 * ((m.accBound : ℤ) - (grp id)[a].acc).toNat ≤
        (!(grp id)[b].isRed).toNat + 2 * ((m.accBound : ℤ) - (grp id)[b].acc).toNat :=
    flatMap_range_key_mono (2 ^ (1 + m.bAcc))
      (fun k => ptsR.filter fun p => p.subId == id &&
        decide ((!p.isRed).toNat + 2 * ((m.accBound : ℤ) - p.acc).toNat == k))
      (fun p => (!p.isRed).toNat + 2 * ((m.accBound : ℤ) - p.acc).toNat)
      (fun k _ p hp => beq_iff_eq.mp (of_decide_eq_true
        ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).2)) hab hb
  have hmem_i : (grp id)[i] ∈ ptsR := by
    obtain ⟨k, _, hpf⟩ := List.mem_flatMap.mp (List.getElem_mem hi)
    exact (List.mem_filter.mp hpf).1
  have hmem_j : (grp id)[j] ∈ ptsR := by
    obtain ⟨k, _, hpf⟩ := List.mem_flatMap.mp (List.getElem_mem hj)
    exact (List.mem_filter.mp hpf).1
  have hacc_i := hinvR.hacc _ hmem_i
  have hacc_j := hinvR.hacc _ hmem_j
  have hri_k : (!((grp id)[i]).isRed).toNat = 0 := by simp [hri]
  have hbj_k : (!((grp id)[j]).isRed).toNat = 1 := by simp [hbj]
  have hkey_ne : (!((grp id)[i]).isRed).toNat + 2 * (m.accBound - (grp id)[i].acc).toNat ≠
      (!((grp id)[j]).isRed).toNat + 2 * (m.accBound - (grp id)[j].acc).toNat := by omega
  have hlt_iff : (!((grp id)[i]).isRed).toNat + 2 * (m.accBound - (grp id)[i].acc).toNat <
      (!((grp id)[j]).isRed).toNat + 2 * (m.accBound - (grp id)[j].acc).toNat ↔
      (grp id)[j].acc ≤ (grp id)[i].acc := by omega
  refine ⟨fun hij => decide_eq_true (hlt_iff.mp (lt_of_le_of_ne (hkey_mono hij.le hj) hkey_ne)),
    fun hdec => ?_⟩
  have hlt := hlt_iff.mpr (of_decide_eq_true hdec)
  by_contra hge
  have hle := hkey_mono (Nat.le_of_not_lt hge) hi
  omega

private theorem leaf_radixSort_spec (m : BranchMeta) (hm : validBranchMeta m = true)
    (ptsR : List DomPoint) (hinvR : BentleyInv m.par m.rounds m.accBound m.part.crossing.length
      m.rounds ptsR) :
    let sorted := radixSortLSB (1 + m.bAcc + m.par.bSub)
      (ptsR.map fun p => (leafSortKey m.accBound m.bAcc m.par.bSub p, p))
    countLeafSorted (sorted.map Prod.snd) =
      domPairCount m.par.topWeights (fun r b => decide (b ≤ r)) ptsR := by
  intro sorted
  let grp : ℕ → List DomPoint := fun id =>
    (List.range (2 ^ (1 + m.bAcc))).flatMap fun k =>
      ptsR.filter fun p => p.subId == id &&
        decide ((!p.isRed).toNat + 2 * (m.accBound - p.acc).toNat == k)
  have hleaf : ∀ p ∈ ptsR, p.coords = [] := fun p hp => by
    rcases hinvR.hbud p.subId (hinvR.hsub p hp) p
        (List.mem_filter.mpr ⟨hp, beq_self_eq_true _⟩) with h0 | hle
    · exact List.eq_nil_of_length_eq_zero h0
    · exact List.eq_nil_of_length_eq_zero (by omega)
  have hcount : countLeafSorted (sorted.map Prod.snd) =
      domPairCount m.par.topWeights (fun r b => decide (b ≤ r)) (sorted.map Prod.snd) := by
    rw [leaf_radixSort_flat m hm ptsR hinvR]
    refine countLeafSorted_flatMap_range_eq_domPairCount _ _ _ grp
      (fun id _ p hp => by
        obtain ⟨k, _, hpf⟩ := List.mem_flatMap.mp hp
        exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hpf).2).1)
      (fun id _ p hp => by
        obtain ⟨k, _, hpf⟩ := List.mem_flatMap.mp hp; exact hleaf p (List.mem_filter.mp hpf).1)
      fun id _ i j hi hj hri hbj => leaf_radixSort_grp_mono m ptsR hinvR id i j hi hj hri hbj
  have hperm_s : (sorted.map Prod.snd).Perm ptsR := by
    have h1 := (perm_radixSortLSB (1 + m.bAcc + m.par.bSub)
      (ptsR.map fun p => (leafSortKey m.accBound m.bAcc m.par.bSub p, p))).map Prod.snd
    simpa only [List.map_map, Function.comp_def, List.map_id'] using h1
  exact hcount.trans (domPairCount_perm _ _ hperm_s)

/-- Iterating `(fun q => (q.1, bentleyPass q.1 q.2))` preserves the fixed parameters `par`. -/
theorem step_iterate_eq (par : DomPassParams) (pts : List DomPoint) (t : ℕ) :
    (fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[t] (par, pts) =
      (par, (bentleyPass par)^[t] pts) := by
  induction t generalizing pts with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply, ih]

private theorem countBranch_eq_domPairCount (m : BranchMeta) (hm : validBranchMeta m = true)
    (idx : ℕ) :
    countBranch m idx = domPairCount m.par.topWeights (fun r b => decide (b ≤ r))
      (initPoints m.part (BitString.lowBits m.part.freeVars.length idx)) := by
  have ⟨hbSub, hinv0⟩ :=
    validBranchMeta_bentleyInv m hm (BitString.lowBits m.part.freeVars.length idx)
  have hspec := bentleyPass_iterate_spec m.par (fun r b => decide (b ≤ r))
    m.rounds m.accBound m.part.crossing.length hbSub _ hinv0 m.rounds le_rfl
  have hpts : runBentleyBranch m idx =
      (bentleyPass m.par)^[m.rounds]
        (initPoints m.part (BitString.lowBits m.part.freeVars.length idx)) := by
    simp only [runBentleyBranch, hm, ↓reduceIte, step_iterate_eq]
  rw [countBranch, hpts, leaf_radixSort_spec m hm _ hspec.2.1, hspec.1]

/-- Output count upper bound `countBranch m idx ≤ 2 ^ (2 * m.part.scaleS)` for valid `m`. -/
theorem countBranch_le_pow (m : BranchMeta) (hm : validBranchMeta m = true) (idx : ℕ) :
    countBranch m idx ≤ 2 ^ (2 * m.part.scaleS) := by
  rw [countBranch_eq_domPairCount m hm]
  have hm' := hm
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm'
  rcases hm' with ⟨⟨⟨⟨⟨⟨⟨⟨hsL, hsR⟩, _⟩, hpar⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hle := domPairCount_initPoints_le m.part (BitString.lowBits m.part.freeVars.length idx)
  rw [hsL, hsR, ← Nat.two_mul] at hle
  rw [hpar]
  exact hle

private theorem partition_assign_left_inv (P : SparsePartition)
    (hndV : (P.leftVars ++ P.rightVars ++ P.freeVars).Nodup)
    (hcov : ∀ i : Fin P.form.n, i.val ∈ P.leftVars ++ P.rightVars ++ P.freeVars)
    (x : BitString P.form.n) :
    let toK (vars : List ℕ) :=
      (evalBits vars.length (vars.map fun v => if h : v < P.form.n then x ⟨v, h⟩ else false))
    (fun i => combineAssign P (BitString.lowBits P.leftVars.length (toK P.leftVars))
      (BitString.lowBits P.rightVars.length (toK P.rightVars))
      (BitString.lowBits P.freeVars.length (toK P.freeVars)) i.val) = x := by
  intro toK; funext i
  let aL := BitString.lowBits P.leftVars.length (toK P.leftVars)
  let aR := BitString.lowBits P.rightVars.length (toK P.rightVars)
  let aF := BitString.lowBits P.freeVars.length (toK P.freeVars)
  have hca := combineAssign_eval P aL aR aF hndV
    (length_lowBits _ _) (length_lowBits _ _) (length_lowBits _ _)
  have hrec (vars : List ℕ)
      (hca_v : ∀ j (hj : j < vars.length),
        combineAssign P aL aR aF vars[j] =
          (BitString.lowBits vars.length (toK vars))[j]'(by rw [length_lowBits]; exact hj))
      (hiv : i.val ∈ vars) : combineAssign P aL aR aF i.val = x i := by
    obtain ⟨j, hj, hij⟩ := List.mem_iff_getElem.mp hiv
    have hlb : BitString.lowBits vars.length (toK vars) =
        vars.map fun v => if h : v < P.form.n then x ⟨v, h⟩ else false :=
      evalBits_of_len_eq (length_lowBits _ _) (by simp)
        (evalBits_lowBits _ _ (evalBits_lt _ _))
    have hget := hca_v j hj; rw [hij] at hget
    rw [hget]
    simp only [hlb, List.getElem_map, dite_eq_left (hij ▸ i.isLt)]
    simp [hij]
  rcases List.mem_append.mp (hcov i) with hmLR | hmF
  · rcases List.mem_append.mp hmLR with hmL | hmR
    · exact hrec P.leftVars (fun j hj => hca.1 j hj) hmL
    · exact hrec P.rightVars (fun j hj => hca.2.1 j hj) hmR
  · exact hrec P.freeVars (fun j hj => hca.2.2 j hj) hmF

private theorem partition_assign_right_inv (P : SparsePartition)
    (hpermV : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range P.form.n))
    (t : Fin (2 ^ P.freeVars.length) × Fin (2 ^ P.leftVars.length) ×
      Fin (2 ^ P.rightVars.length)) :
    let ofT : BitString P.form.n := fun i => combineAssign P
      (BitString.lowBits P.leftVars.length t.2.1.val)
      (BitString.lowBits P.rightVars.length t.2.2.val)
      (BitString.lowBits P.freeVars.length t.1.val) i.val
    let toK (vars : List ℕ) : Fin (2 ^ vars.length) :=
      ⟨evalBits vars.length (vars.map fun v => if h : v < P.form.n then ofT ⟨v, h⟩ else false),
        evalBits_lt _ _⟩
    (toK P.freeVars, toK P.leftVars, toK P.rightVars) = t := by
  intro ofT toK
  have hca := combineAssign_eval P
    (BitString.lowBits P.leftVars.length t.2.1.val)
    (BitString.lowBits P.rightVars.length t.2.2.val)
    (BitString.lowBits P.freeVars.length t.1.val) (hpermV.nodup_iff.mpr List.nodup_range)
    (length_lowBits _ _) (length_lowBits _ _) (length_lowBits _ _)
  have hrec (vars : List ℕ) (bits : List Bool) (hlen : bits.length = vars.length)
      (k : Fin (2 ^ vars.length)) (hbits : bits = BitString.lowBits vars.length k.val)
      (hsub : ∀ v ∈ vars, v < P.form.n)
      (hca_v : ∀ j (hj : j < vars.length),
        ofT ⟨vars[j], hsub _ (List.getElem_mem hj)⟩ = bits[j]'(by omega)) :
      toK vars = k := by
    ext
    have hmap : (vars.map fun v => if h : v < P.form.n then ofT ⟨v, h⟩ else false) = bits := by
      refine List.ext_getElem (by simp [hlen]) fun j hj _ => ?_
      simp only [List.length_map] at hj
      simp only [List.getElem_map, dite_eq_left (hsub _ (List.getElem_mem hj))]
      exact hca_v j hj
    dsimp only [toK]; rw [hmap, hbits, evalBits_lowBits _ _ k.isLt]
  refine Prod.ext (hrec P.freeVars _ (length_lowBits _ _) t.1 rfl
    (fun v hv => List.mem_range.mp (hpermV.subset (List.mem_append_right _ hv))) hca.2.2)
    (Prod.ext (hrec P.leftVars _ (length_lowBits _ _) t.2.1 rfl
      (fun v hv => List.mem_range.mp (hpermV.subset (List.mem_append_left _
        (List.mem_append_left _ hv)))) hca.1)
      (hrec P.rightVars _ (length_lowBits _ _) t.2.2 rfl
        (fun v hv => List.mem_range.mp (hpermV.subset (List.mem_append_left _
          (List.mem_append_right _ hv)))) hca.2.1))

private theorem partition_assign_equiv (P : SparsePartition)
    (hpermV : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range P.form.n)) :
    let T := Fin (2 ^ P.freeVars.length) × Fin (2 ^ P.leftVars.length) ×
      Fin (2 ^ P.rightVars.length)
    ∃ e : T ≃ BitString P.form.n, ∀ t,
      e t = fun i => combineAssign P (BitString.lowBits P.leftVars.length t.2.1.val)
        (BitString.lowBits P.rightVars.length t.2.2.val)
        (BitString.lowBits P.freeVars.length t.1.val) i.val := by
  intro T
  let toTriple (x : BitString P.form.n) : T :=
    let toK (vars : List ℕ) : Fin (2 ^ vars.length) :=
      ⟨evalBits vars.length (vars.map fun v => if h : v < P.form.n then x ⟨v, h⟩ else false),
        evalBits_lt _ _⟩
    (toK P.freeVars, toK P.leftVars, toK P.rightVars)
  let ofTriple (t : T) : BitString P.form.n :=
    fun i => combineAssign P (BitString.lowBits P.leftVars.length t.2.1.val)
      (BitString.lowBits P.rightVars.length t.2.2.val)
      (BitString.lowBits P.freeVars.length t.1.val) i.val
  exact ⟨⟨ofTriple, toTriple, partition_assign_right_inv P hpermV,
    fun x => partition_assign_left_inv P (hpermV.nodup_iff.mpr List.nodup_range)
      (fun i => hpermV.symm.subset (List.mem_range.mpr i.isLt)) x⟩, fun _ => rfl⟩

/-- Exact `#SAT` correctness of `countPartitionSharpSAT` when the partition invariants hold. -/
theorem countPartitionSharpSAT_eq (P : SparsePartition)
    (hpermV : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range P.form.n))
    (hpermG : (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm P.form.bottomGates)
    (hLonly : ∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0)
    (hRonly : ∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0)
    (hLs : P.leftVars.length = P.scaleS) (hRs : P.rightVars.length = P.scaleS) :
    countPartitionSharpSAT P =
      Finset.card (Finset.univ.filter fun x : BitString P.form.n =>
        evalSparseForm P.form x = true) := by
  let m := mkBranchMeta P
  have hm : validBranchMeta m = true := by
    have hfl : P.freeVars.length ≤ P.form.n := by
      have hlen := hpermV.length_eq
      rw [List.length_append, List.length_append, List.length_range] at hlen; omega
    have hsum : (P.crossing.map fun g => g.topW.natAbs).sum +
        (P.leftOnly.map fun g => g.topW.natAbs).sum +
        (P.rightOnly.map fun g => g.topW.natAbs).sum =
        (P.form.bottomGates.map fun g => g.topW.natAbs).sum := by
      rw [← List.sum_append, ← List.map_append, ← List.sum_append, ← List.map_append]
      exact (hpermG.map _).sum_eq
    simp [m, mkBranchMeta, validBranchMeta, hLs, hRs, hfl, hsum]
  dsimp only [countPartitionSharpSAT]
  have hsum_kF : ((List.range (2 ^ P.freeVars.length)).map (countBranch m)).sum =
      ∑ kF : Fin (2 ^ P.freeVars.length), ∑ kL : Fin (2 ^ P.leftVars.length),
        ∑ kR : Fin (2 ^ P.rightVars.length),
          if evalSparseForm P.form (fun i => combineAssign P
            (BitString.lowBits P.leftVars.length kL.val)
            (BitString.lowBits P.rightVars.length kR.val)
            (BitString.lowBits P.freeVars.length kF.val) i.val)
          then 1 else 0 := by
    rw [← List.sum_ofFn]
    congr 1; refine List.ext_getElem (by simp) fun idx hidx _ => ?_
    simp only [List.length_map, List.length_range] at hidx
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      countBranch_eq_domPairCount m hm]
    exact domPairCount_initPoints P _ hpermV hpermG hLonly hRonly (length_lowBits _ _)
  rw [hsum_kF, Finset.card_filter]
  simp_rw [← Fintype.sum_prod_type']
  obtain ⟨e, he⟩ := partition_assign_equiv P hpermV
  exact Fintype.sum_equiv e
    (fun t => if evalSparseForm P.form (fun i => combineAssign P
      (BitString.lowBits P.leftVars.length t.2.1.val)
      (BitString.lowBits P.rightVars.length t.2.2.val)
      (BitString.lowBits P.freeVars.length t.1.val) i.val) then (1 : ℕ) else 0)
    (fun a => if evalSparseForm P.form a = true then (1 : ℕ) else 0)
    fun t => by rw [he t]

/-! ### 3. Binomial Potential Bound (`(16 + 1)` Trick) -/

private theorem seventeen_pow_le_two_pow_mul_sixteen_pow (m : ℕ) :
    17 ^ m ≤ 2 ^ (m / 11 + 10) * 16 ^ m := by
  have h11 : 17 ^ 11 ≤ 2 * 16 ^ 11 := by decide
  have hr_lt : m % 11 ≤ 10 := by omega
  have hq : m = 11 * (m / 11) + m % 11 := (Nat.div_add_mod m 11).symm
  have hpow11 : 17 ^ (11 * (m / 11)) ≤ 2 ^ (m / 11) * 16 ^ (11 * (m / 11)) := by
    rw [Nat.pow_mul, Nat.pow_mul (16 : ℕ) 11, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h11 _
  have hpow_r : 17 ^ (m % 11) ≤ 2 ^ (m % 11) * 16 ^ (m % 11) := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide : 17 ≤ 2 * 16) _
  calc 17 ^ m = 17 ^ (11 * (m / 11)) * 17 ^ (m % 11) := by rw [← pow_add, ← hq]
    _ ≤ (2 ^ (m / 11) * 16 ^ (11 * (m / 11))) * (2 ^ (m % 11) * 16 ^ (m % 11)) :=
        Nat.mul_le_mul hpow11 hpow_r
    _ = (2 ^ (m / 11) * 2 ^ (m % 11)) * (16 ^ (11 * (m / 11)) * 16 ^ (m % 11)) := by ring
    _ = 2 ^ (m / 11 + m % 11) * 16 ^ m := by rw [← pow_add, ← pow_add, ← hq]
    _ ≤ 2 ^ (m / 11 + 10) * 16 ^ m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hr_lt _))

/-- Pure-`ℕ` binomial bound: `Nat.choose (s + d + 2) (d + 1) ≤ 2 ^ (s / 4 + 14)` whenever
`36 * d ≤ s`. -/
private theorem choose_sparse_le (s d : ℕ) (hd : 36 * d ≤ s) :
    Nat.choose (s + d + 2) (d + 1) ≤ 2 ^ (s / 4 + 14) := by
  have hbin : Nat.choose (s + d + 2) (d + 1) * 16 ^ (s + 1) ≤ 17 ^ (s + d + 2) := by
    have hadd := add_pow (1 : ℕ) 16 (s + d + 2)
    have hmem : d + 1 ∈ Finset.range (s + d + 3) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun k => 1 ^ k * 16 ^ (s + d + 2 - k) *
      Nat.choose (s + d + 2) k) (fun _ _ => Nat.zero_le _) hmem
    have hsub : s + d + 2 - (d + 1) = s + 1 := by omega
    rw [one_pow, one_mul, hsub, mul_comm (16 ^ (s + 1))] at hsingle
    exact hsingle.trans_eq (by simpa using hadd.symm)
  have h17 := seventeen_pow_le_two_pow_mul_sixteen_pow (s + d + 2)
  have h16_split : 16 ^ (s + d + 2) = 16 ^ (s + 1) * 2 ^ (4 * (d + 1)) := by
    rw [show s + d + 2 = (s + 1) + (d + 1) by omega, pow_add, show (16 : ℕ) = 2 ^ 4 by decide,
      ← Nat.pow_mul, ← Nat.pow_mul]
  have hcancel : Nat.choose (s + d + 2) (d + 1) ≤ 2 ^ ((s + d + 2) / 11 + 10 + 4 * (d + 1)) := by
    have h1 : Nat.choose (s + d + 2) (d + 1) * 16 ^ (s + 1) ≤
        (2 ^ ((s + d + 2) / 11 + 10) * 2 ^ (4 * (d + 1))) * 16 ^ (s + 1) := by
      calc _ ≤ 17 ^ (s + d + 2) := hbin
        _ ≤ 2 ^ ((s + d + 2) / 11 + 10) * 16 ^ (s + d + 2) := h17
        _ = _ := by rw [h16_split]; ring
    rw [← pow_add] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide))
  have hexp : (s + d + 2) / 11 + 10 + 4 * (d + 1) ≤ s / 4 + 14 := by
    set q := (s + d + 2) / 11
    have hq : 11 * q ≤ s + d + 2 := Nat.mul_div_le _ 11
    set u := s / 4
    have hu : s ≤ 4 * u + 3 := by omega
    have h99 : 99 * (q + 4 * d) < 99 * (u + 1) := by
      calc 99 * (q + 4 * d) = 9 * (11 * q) + 11 * (36 * d) := by ring
        _ ≤ 9 * (s + d + 2) + 11 * s := by nlinarith [hq, hd]
        _ ≤ 21 * s + 18 := by omega
        _ ≤ 21 * (4 * u + 3) + 18 := by nlinarith [hu]
        _ < 99 * (u + 1) := by omega
    omega
  exact hcancel.trans (Nat.pow_le_pow_right (by decide) hexp)

/-- Total potential of the initial red-blue point set equals `branchPotBound m` for valid `m`.
-/
theorem totalPot_init_eq_branchPotBound (m : BranchMeta) (hm : validBranchMeta m = true)
    (aF : List Bool) :
    totalPot 1 (initPoints m.part aF) = branchPotBound m := by
  have hm' := hm
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm'
  rcases hm' with ⟨⟨⟨⟨⟨⟨⟨⟨hsL, hsR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  set s := m.part.scaleS
  set d := m.part.crossing.length
  have hlenG : (initPoints m.part aF).length = 2 ^ (s + 1) := by
    simp only [initPoints, List.length_append, List.length_map, length_allMasks, hsL, hsR,
      pow_succ']
    ring
  have hG : (initPoints m.part aF).filter (fun p => p.subId == 0) = initPoints m.part aF :=
    List.filter_eq_self.mpr fun q hq => by
      simp only [initPoints, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [redPoint, bluePoint]
  have hhead : (initPoints m.part aF).headD default ∈ initPoints m.part aF := by
    cases h : initPoints m.part aF with
    | nil => have := congrArg List.length h; rw [hlenG] at this; exact absurd this (by positivity)
    | cons _ _ => simp
  have hcoords : ((initPoints m.part aF).headD default).coords.length = d := by
    dsimp only [initPoints] at hhead ⊢
    rcases (by simpa only [List.mem_append, List.mem_map] using hhead) with
      ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ <;> rw [← hEq] <;> simp [redPoint, bluePoint, d]
  simp only [totalPot, List.range_one, List.map_singleton, List.sum_singleton, hG, groupPot,
    hcoords, hlenG]
  have hclog' : Nat.clog 2 (2 ^ (s + 1)) = s + 1 := Nat.clog_pow _ _ (by decide)
  rw [hclog']
  simp only [branchPotBound, hm, ↓reduceIte, potFactor, pow_succ]
  dsimp only [s, d]; ring

/-- Exponential worklist potential bound: when `36 * d ≤ s`,
`branchPotBound m ≤ 2 ^ (s + s / 4 + 16)`. -/
theorem branchPotBound_sparse_le (m : BranchMeta)
    (hd : 36 * m.part.crossing.length ≤ m.part.scaleS) :
    branchPotBound m ≤ 2 ^ (m.part.scaleS + m.part.scaleS / 4 + 16) := by
  by_cases hm : validBranchMeta m = true
  · simp only [branchPotBound, hm, ↓reduceIte, potFactor]
    have hch := choose_sparse_le m.part.scaleS m.part.crossing.length hd
    have hsub : 2 * Nat.choose (m.part.scaleS + 1 + m.part.crossing.length + 1)
        (m.part.crossing.length + 1) - 1 ≤
        2 * Nat.choose (m.part.scaleS + m.part.crossing.length + 2)
          (m.part.crossing.length + 1) := by
      have : m.part.scaleS + 1 + m.part.crossing.length + 1 =
          m.part.scaleS + m.part.crossing.length + 2 := by omega
      rw [this]; exact Nat.sub_le _ _
    calc _ ≤ 2 * (2 ^ (m.part.scaleS / 4 + 14)) * 2 ^ (m.part.scaleS + 1) :=
          Nat.mul_le_mul_right _ (hsub.trans (Nat.mul_le_mul_left 2 hch))
      _ = 2 ^ (m.part.scaleS + m.part.scaleS / 4 + 16) := by
          rw [← pow_succ' 2 (m.part.scaleS / 4 + 14), ← pow_add]; congr 1; omega
  · simp only [branchPotBound, hm, Bool.false_eq_true, ↓reduceIte]
    exact Nat.one_le_two_pow


end Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo
