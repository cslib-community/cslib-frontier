/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.BentleyDominance
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT.Partition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bentley Dominance Evaluation for Sparse Depth-Two Threshold `#SAT`

Reduces `#SAT` on a partitioned sparse depth-two threshold circuit (`SparsePartition`) to
`2 ^ freeVars.length` calls to `Cslib.Algorithms.BentleyDominance`, together with exact `#SAT`
correctness, the `(16 + 1)` binomial worklist bound, and native `Turing.MultiTapeTM.ComputableInO`
multi-tape complexity certificates.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.BranchMeta`: validated metadata bundle
  passed across the outer free-variable loop.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.countBranch`: counts `(aL, aR)` pairs
  satisfying `evalSparseForm` for a fixed free-variable assignment `aF` via `bentleyPass`, one
  final `radixSortLSB`, and `countLeafSorted`.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.countPartitionSharpSAT`: outer binary
  loop summing `countBranch` across all `2 ^ P.freeVars.length` assignments `aF`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.countPartitionSharpSAT_eq`: exact
  model count equality with `evalSparseForm`.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.choose_sparse_le`: pure-`ℕ` binomial
  bound `Nat.choose (s + d + 2) (d + 1) ≤ 2 ^ (s / 4 + 14)` when `36 * d ≤ s`.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computableInO_countBranch`: native
  multi-tape TM `ComputableInO` time and space bound for a single `countBranch` call.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computableInO_countSafePartition`:
  native multi-tape TM `ComputableInO` time and space bound `O(2 ^ (n - (s - s / 4)) * poly)`
  for counting on the safe partition `safePartition c x`.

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
@[expose] def initPoints (P : SparsePartition) (aF : List Bool) : List DomPoint :=
  (allMasks P.leftVars.length).map (redPoint P aF) ++
    (allMasks P.rightVars.length).map (bluePoint P aF)

/-- Leaf LSB radix-sort key: `[!isRed]` (LSB), `(A - acc).toNat` ascending (`acc` descending),
and `subId` (MSB). -/
@[expose] def leafSortKey (A bAcc bSub : ℕ) (p : DomPoint) : List Bool :=
  [!p.isRed] ++ BitString.lowBits bAcc (A - p.acc).toNat ++ BitString.lowBits bSub p.subId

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
  deriving DecidableEq, Inhabited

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
@[expose] def runBentleyBranch (m : BranchMeta) (idx : ℕ) : List DomPoint :=
  let count := if validBranchMeta m then m.rounds else 0
  let init := if validBranchMeta m then
    (m.par, initPoints m.part (BitString.lowBits m.part.freeVars.length idx)) else (default, [])
  ((fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[count] init).2

/-- Count satisfying `(aL, aR)` pairs for free-variable assignment index `idx`. -/
@[expose] def countBranch (m : BranchMeta) (idx : ℕ) : ℕ :=
  let ptsR := runBentleyBranch m idx
  let keyed := ptsR.map fun p => (leafSortKey m.accBound m.bAcc m.par.bSub p, p)
  let sorted := radixSortLSB (1 + m.bAcc + m.par.bSub) keyed
  countLeafSorted (sorted.map Prod.snd)

/-- Sum `countBranch` over all `2 ^ P.freeVars.length` free-variable assignments. -/
@[expose] def countPartitionSharpSAT (P : SparsePartition) : ℕ :=
  let m := mkBranchMeta P
  ((List.range (2 ^ P.freeVars.length)).map (countBranch m)).sum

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
    exact sum_sublist_le_sum (m.part.crossing.take p.coords.length) m.part.crossing
      (List.take_sublist _ _) (fun g => g.topW.natAbs)
  have hacc_le : p.acc.natAbs + (m.part.crossing.map fun g => g.topW.natAbs).sum ≤ m.accBound := by
    simp only [initPoints, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨aL, _, rfl⟩ | ⟨aR, _, rfl⟩
    · rw [hmAcc]; exact validBranchMeta_hacc_red m.part aF aL hWsum
    · rw [hmAcc]; exact validBranchMeta_hacc_blue m.part aF aR hWsum
  exact (Nat.add_le_add_left htw _).trans hacc_le

private theorem validBranchMeta_bentleyInv (m : BranchMeta) (hm : validBranchMeta m = true)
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

private theorem step_iterate_eq (par : DomPassParams) (pts : List DomPoint) (t : ℕ) :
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

private theorem countBranch_le_pow (m : BranchMeta) (hm : validBranchMeta m = true) (idx : ℕ) :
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
theorem choose_sparse_le (s d : ℕ) (hd : 36 * d ≤ s) :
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

private theorem totalPot_init_eq_branchPotBound (m : BranchMeta) (hm : validBranchMeta m = true)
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

/-! ### 4. Native Multi-Tape TM Complexity Bounds -/

/-- Safe partition wrapper: returns `computePartition c (extractSparseForm x)` when
`sparseDepthTwoGuardBool c x && sparseThresholdN0 c ≤ x.1`, and `default` otherwise. -/
@[expose] def safePartition (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) :
    SparsePartition :=
  if sparseDepthTwoGuardBool c x && decide (sparseThresholdN0 c ≤ x.1) then
    computePartition c (extractSparseForm x)
  else
    default

/-- Validated partition wrapper for any input `x`. -/
@[expose] def safeBranchMeta (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) : BranchMeta :=
  mkBranchMeta (safePartition c x)

private theorem safeBranchMeta_valid (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) :
    validBranchMeta (safeBranchMeta c x) = true ∧
    36 * (safeBranchMeta c x).part.crossing.length ≤ (safeBranchMeta c x).part.scaleS ∧
    (safePartition c x).freeVars.length + 2 * (safePartition c x).scaleS ≤ x.1 := by
  by_cases h : sparseDepthTwoGuardBool c x && decide (sparseThresholdN0 c ≤ x.1)
  · have hg : sparseDepthTwoGuard c x :=
      (sparseDepthTwoGuardBool_eq c x).mp ((Bool.and_eq_true _ _).mp h).1
    have hn0 : sparseThresholdN0 c ≤ x.1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    obtain ⟨hn_eq, _, hw_len, htot⟩ := extractSparseForm_invariants x hg
    obtain ⟨hform, _, _, _, hL, hR, hF, _, _, h4s, _, hpermG, _, _, h36⟩ :=
      partition_spec c (extractSparseForm x) (hn_eq.symm ▸ htot) (hn_eq.symm ▸ hn0)
        (fun g hg' => hn_eq.symm ▸ hw_len g hg')
    have hsum :
        ((computePartition c (extractSparseForm x)).crossing.map fun g => g.topW.natAbs).sum +
        ((computePartition c (extractSparseForm x)).leftOnly.map fun g => g.topW.natAbs).sum +
        ((computePartition c (extractSparseForm x)).rightOnly.map fun g => g.topW.natAbs).sum =
        ((extractSparseForm x).bottomGates.map fun g => g.topW.natAbs).sum := by
      rw [← List.sum_append, ← List.map_append, ← List.sum_append, ← List.map_append]
      exact (hpermG.map _).sum_eq
    have hv : validBranchMeta (mkBranchMeta (computePartition c (extractSparseForm x))) = true := by
      have hfl : (computePartition c (extractSparseForm x)).freeVars.length ≤
          (computePartition c (extractSparseForm x)).form.n := by rw [hform]; omega
      have hsum' :
          ((computePartition c (extractSparseForm x)).crossing.map fun g => g.topW.natAbs).sum +
          ((computePartition c (extractSparseForm x)).leftOnly.map fun g => g.topW.natAbs).sum +
          ((computePartition c (extractSparseForm x)).rightOnly.map fun g => g.topW.natAbs).sum =
          ((computePartition c (extractSparseForm x)).form.bottomGates.map
            fun g => g.topW.natAbs).sum := hsum
      simp [mkBranchMeta, validBranchMeta, hL, hR, hfl, hsum']
    have hlen : (computePartition c (extractSparseForm x)).freeVars.length +
        2 * (computePartition c (extractSparseForm x)).scaleS ≤ x.1 := by
      rw [hF, hn_eq]; omega
    simpa [safeBranchMeta, safePartition, h] using ⟨hv, h36, hlen⟩
  · simp only [safeBranchMeta, safePartition, h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · simp only [mkBranchMeta, validBranchMeta,
        show (default : SparsePartition).leftVars = [] from rfl,
        show (default : SparsePartition).rightVars = [] from rfl,
        show (default : SparsePartition).freeVars = [] from rfl,
        show (default : SparsePartition).scaleS = 0 from rfl,
        show (default : SparsePartition).crossing = [] from rfl,
        show (default : SparsePartition).leftOnly = [] from rfl,
        show (default : SparsePartition).rightOnly = [] from rfl,
        show (default : SparsePartition).form = default from rfl,
        show (default : SparseCircuitForm).bottomGates = [] from rfl,
        List.length_nil, List.map_nil, List.sum_nil, Nat.zero_le, Nat.add_zero,
        decide_true, Bool.and_true]
    · rw [show (mkBranchMeta default).part = default from rfl,
        show (default : SparsePartition).crossing = [] from rfl,
        show (default : SparsePartition).scaleS = 0 from rfl]
      decide
    · show (default : SparsePartition).freeVars.length +
          2 * (default : SparsePartition).scaleS ≤ x.1
      rw [show (default : SparsePartition).freeVars = [] from rfl,
        show (default : SparsePartition).scaleS = 0 from rfl]
      exact Nat.zero_le _

private theorem computableInPolyTime_maskDot :
    ComputableInPolyTime (fun p : (List ℕ × List Bool) × List ℤ => maskDot p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) encBits) (encList encIntBin)) encIntBin := by
  open ComputableInPolyTime in
  let encPairs := encProd (encList encNat) encBits
  let encW := encList encIntBin
  let encS := encProd encPairs encW
  let encP := encProd encNat encBool
  have hz := (zip encNat encBool).comp
    ((fst encPairs encW).fst'.prod (bitsToList.comp (fst encPairs encW).snd'))
  have hxW := (snd encPairs encW).comp (fst encS encP)
  have ha := snd encS encP
  have hm := mapWithInput
    (f := fun (q : (List ℕ × List Bool) × List ℤ) (p : ℕ × Bool) =>
      if p.2 then q.2.getD p.1 0 else 0) hz
    (ComputableInPolyTime.ite ha.snd'
      (listGetD_binary (encA := encIntBin) (0 : ℤ) hxW ha.fst')
      (const (0 : ℤ)))
  exact (intBin_sum.comp hm).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_redPoint :
    ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      redPoint p.1.1 p.1.2 p.2)
      (encProd (encProd encSparsePartition encBits) encBits) encDomPoint := by
  open ComputableInPolyTime in
  let encL := encProd encSparsePartition encBits
  have hP := (fst encL encBits).fst'
  have haF := (fst encL encBits).snd'
  have haL := snd encL encBits
  have hP' := hP.comp (fst (encProd encL encBits) encBottomGate)
  have haF' := haF.comp (fst (encProd encL encBits) encBottomGate)
  have haL' := haL.comp (fst (encProd encL encBits) encBottomGate)
  have hg := snd (encProd encL encBits) encBottomGate
  have hcoords : ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      (p.1.1.crossing.map fun g => maskDot p.1.1.leftVars p.2 g.weights).reverse)
      (encProd encL encBits) (encList encIntBin) :=
    (listReverse encIntBin).comp (mapWithInput
      (f := fun (p : (SparsePartition × List Bool) × List Bool) (g : BottomGate) =>
        maskDot p.1.1.leftVars p.2 g.weights)
      (encSparsePartition_crossing_polyTime hP)
      (computableInPolyTime_maskDot.comp
        (((encSparsePartition_leftVars_polyTime hP').prod haL').prod
          (encBottomGate_weights_polyTime hg))))
  have hdir : ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      maskDot p.1.1.leftVars p.2 p.1.1.form.topDirect +
        maskDot p.1.1.freeVars p.1.2 p.1.1.form.topDirect)
      (encProd encL encBits) encIntBin :=
    intBin_add'
      (computableInPolyTime_maskDot.comp
        (((encSparsePartition_leftVars_polyTime hP).prod haL).prod
          (encSparseCircuitForm_topDirect_polyTime (encSparsePartition_form_polyTime hP))))
      (computableInPolyTime_maskDot.comp
        (((encSparsePartition_freeVars_polyTime hP).prod haF).prod
          (encSparseCircuitForm_topDirect_polyTime (encSparsePartition_form_polyTime hP))))
  have hgates : ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      (p.1.1.leftOnly.map fun g =>
        if decide (g.bias < maskDot p.1.1.leftVars p.2 g.weights +
          maskDot p.1.1.freeVars p.1.2 g.weights) then g.topW else 0).sum)
      (encProd encL encBits) encIntBin :=
    intBin_sum.comp (mapWithInput
      (f := fun (p : (SparsePartition × List Bool) × List Bool) (g : BottomGate) =>
        if decide (g.bias < maskDot p.1.1.leftVars p.2 g.weights +
          maskDot p.1.1.freeVars p.1.2 g.weights) then g.topW else 0)
      (encSparsePartition_leftOnly_polyTime hP) (by
        have hdot := intBin_add'
          (computableInPolyTime_maskDot.comp
            (((encSparsePartition_leftVars_polyTime hP').prod haL').prod
              (encBottomGate_weights_polyTime hg)))
          (computableInPolyTime_maskDot.comp
            (((encSparsePartition_freeVars_polyTime hP').prod haF').prod
              (encBottomGate_weights_polyTime hg)))
        exact ComputableInPolyTime.ite
          (intBin_lt' (encBottomGate_bias_polyTime hg) hdot)
          (encBottomGate_topW_polyTime hg) (const (0 : ℤ))))
  exact encDomPoint_mk_polyTime (const (0 : ℕ)) (const true) hcoords (intBin_add' hdir hgates)

private theorem computableInPolyTime_blueCoords :
    ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      (p.1.1.crossing.map fun g =>
        (g.bias + 1 - maskDot p.1.1.freeVars p.1.2 g.weights) -
          maskDot p.1.1.rightVars p.2 g.weights).reverse)
      (encProd (encProd encSparsePartition encBits) encBits) (encList encIntBin) := by
  open ComputableInPolyTime in
  let encL := encProd encSparsePartition encBits
  have hP := (fst encL encBits).fst'
  have hP' := hP.comp (fst (encProd encL encBits) encBottomGate)
  have haF' := (fst encL encBits).snd'.comp (fst (encProd encL encBits) encBottomGate)
  have haR' := (snd encL encBits).comp (fst (encProd encL encBits) encBottomGate)
  have hg := snd (encProd encL encBits) encBottomGate
  exact (listReverse encIntBin).comp (mapWithInput
    (f := fun (p : (SparsePartition × List Bool) × List Bool) (g : BottomGate) =>
      (g.bias + 1 - maskDot p.1.1.freeVars p.1.2 g.weights) -
        maskDot p.1.1.rightVars p.2 g.weights)
    (encSparsePartition_crossing_polyTime hP)
    (intBin_sub' (intBin_sub' (intBin_add' (encBottomGate_bias_polyTime hg) (const (1 : ℤ)))
      (computableInPolyTime_maskDot.comp
        (((encSparsePartition_freeVars_polyTime hP').prod haF').prod
          (encBottomGate_weights_polyTime hg))))
      (computableInPolyTime_maskDot.comp
        (((encSparsePartition_rightVars_polyTime hP').prod haR').prod
          (encBottomGate_weights_polyTime hg)))))

private theorem computableInPolyTime_bluePoint :
    ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      bluePoint p.1.1 p.1.2 p.2)
      (encProd (encProd encSparsePartition encBits) encBits) encDomPoint := by
  open ComputableInPolyTime in
  let encL := encProd encSparsePartition encBits
  have hP := (fst encL encBits).fst'
  have haF := (fst encL encBits).snd'
  have haR := snd encL encBits
  have hP' := hP.comp (fst (encProd encL encBits) encBottomGate)
  have haF' := haF.comp (fst (encProd encL encBits) encBottomGate)
  have haR' := haR.comp (fst (encProd encL encBits) encBottomGate)
  have hg := snd (encProd encL encBits) encBottomGate
  have hdir : ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      (p.1.1.form.topBias + 1) - maskDot p.1.1.rightVars p.2 p.1.1.form.topDirect)
      (encProd encL encBits) encIntBin :=
    intBin_sub'
      (intBin_add' (encSparseCircuitForm_topBias_polyTime (encSparsePartition_form_polyTime hP))
        (const (1 : ℤ)))
      (computableInPolyTime_maskDot.comp
        (((encSparsePartition_rightVars_polyTime hP).prod haR).prod
          (encSparseCircuitForm_topDirect_polyTime (encSparsePartition_form_polyTime hP))))
  have hgates : ComputableInPolyTime (fun p : (SparsePartition × List Bool) × List Bool =>
      (p.1.1.rightOnly.map fun g =>
        if decide (g.bias < maskDot p.1.1.rightVars p.2 g.weights +
          maskDot p.1.1.freeVars p.1.2 g.weights) then g.topW else 0).sum)
      (encProd encL encBits) encIntBin :=
    intBin_sum.comp (mapWithInput
      (f := fun (p : (SparsePartition × List Bool) × List Bool) (g : BottomGate) =>
        if decide (g.bias < maskDot p.1.1.rightVars p.2 g.weights +
          maskDot p.1.1.freeVars p.1.2 g.weights) then g.topW else 0)
      (encSparsePartition_rightOnly_polyTime hP) (by
        have hdot := intBin_add'
          (computableInPolyTime_maskDot.comp
            (((encSparsePartition_rightVars_polyTime hP').prod haR').prod
              (encBottomGate_weights_polyTime hg)))
          (computableInPolyTime_maskDot.comp
            (((encSparsePartition_freeVars_polyTime hP').prod haF').prod
              (encBottomGate_weights_polyTime hg)))
        exact ComputableInPolyTime.ite
          (intBin_lt' (encBottomGate_bias_polyTime hg) hdot)
          (encBottomGate_topW_polyTime hg) (const (0 : ℤ))))
  exact encDomPoint_mk_polyTime (const (0 : ℕ)) (const false) computableInPolyTime_blueCoords
    (intBin_sub' hdir hgates)

private theorem computableInPolyTime_mkBranchMeta :
    ComputableInPolyTime mkBranchMeta encSparsePartition encBranchMeta := by
  open ComputableInPolyTime in
  have hslack : ComputableInPolyTime
      (fun P : SparsePartition => P.leftVars.length + P.rightVars.length + P.freeVars.length + 1)
      encSparsePartition encNat :=
    binary_add' (binary_add' (binary_add'
      (length_list_binary encNat |>.comp (encSparsePartition_leftVars_polyTime id'))
      (length_list_binary encNat |>.comp (encSparsePartition_rightVars_polyTime id')))
      (length_list_binary encNat |>.comp (encSparsePartition_freeVars_polyTime id'))) (const 1)
  have hmCoord : ComputableInPolyTime maxCoordBound encSparsePartition encNat := by
    have hvals := mapWithInput
      (f := fun (P : SparsePartition) (g : BottomGate) =>
        (P.leftVars.length + P.rightVars.length + P.freeVars.length + 1) *
          (g.weights.map Int.natAbs).sum + g.bias.natAbs + 1)
      (encSparsePartition_crossing_polyTime id')
      (binary_add' (binary_add' (binary_mul' (hslack.comp (fst encSparsePartition encBottomGate))
        (binary_sum.comp (map intBin_natAbs |>.comp
          (encBottomGate_weights_polyTime (snd encSparsePartition encBottomGate)))))
        (intBin_natAbs.comp (encBottomGate_bias_polyTime (snd encSparsePartition encBottomGate))))
        (const 1))
    have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => max p.1.2 p.2)
        (encProd (encProd encNat encNat) encNat) encNat :=
      (ComputableInPolyTime.ite
        (binary_lt' (fst (encProd encNat encNat) encNat).snd'
          (snd (encProd encNat encNat) encNat))
        (snd (encProd encNat encNat) encNat) (fst (encProd encNat encNat) encNat).snd').of_enc_eq
        fun p => congrArg encNat (by
          by_cases h : p.1.2 < p.2
          · simp [h, Nat.le_of_lt]
          · simp [h, Nat.le_of_not_lt])
    have hfold := foldlWith_nat_le (par := fun _ : SparsePartition => (0 : ℕ))
      (step := fun (_ : ℕ) acc a => max acc a)
      (const (0 : ℕ)) hvals (const (0 : ℕ)) (binary_sum.comp hvals) hstep
      (fun _ => Nat.zero_le _) fun _ acc a ha hacc => max_le hacc (List.le_sum_of_mem ha)
    exact hfold.of_enc_eq fun P => by
      congr 1; dsimp only [maxCoordBound]
      rw [List.foldl_map, foldl_max_eq_listMax, Nat.max_eq_right (Nat.zero_le _)]
  have haccBound : ComputableInPolyTime leafAccBound encSparsePartition encNat :=
    binary_mul' (const 2) (binary_add' (binary_add' (binary_add'
      (intBin_natAbs.comp
        (encSparseCircuitForm_topBias_polyTime (encSparsePartition_form_polyTime id')))
      (const 1))
      (binary_mul' hslack (binary_sum.comp (map intBin_natAbs |>.comp
        (encSparseCircuitForm_topDirect_polyTime (encSparsePartition_form_polyTime id'))))))
      (binary_sum.comp (map (intBin_natAbs.comp (encBottomGate_topW_polyTime id')) |>.comp
        (encSparseCircuitForm_bottomGates_polyTime (encSparsePartition_form_polyTime id')))))
  have hrounds : ComputableInPolyTime
      (fun P : SparsePartition => P.scaleS + 1 + P.crossing.length) encSparsePartition encUnary :=
    unary_add' (unary_add' (encSparsePartition_scaleS_polyTime id') (const 1))
      ((length_list encBottomGate).comp (encSparsePartition_crossing_polyTime id'))
  have hpar : ComputableInPolyTime domParams encSparsePartition encDomPassParams :=
    encDomPassParams_mk_polyTime
      ((map (encBottomGate_topW_polyTime id')).comp (encSparsePartition_crossing_polyTime id'))
      (unary_mul' (const 2) hrounds)
      (binary_size.comp (binary_add' (binary_mul' (const 2) hmCoord) (const 1)))
      (intBin_natCast.comp hmCoord)
  exact encBranchMeta_mk_polyTime id' hpar haccBound hmCoord hrounds
    (binary_size.comp (binary_add' (binary_mul' (const 2) haccBound) (const 1)))

private theorem computableInPolyTime_validBranchMeta :
    ComputableInPolyTime validBranchMeta encBranchMeta encBool := by
  open ComputableInPolyTime in
  have hP := encBranchMeta_part_polyTime id'
  have hm := computableInPolyTime_mkBranchMeta.comp hP
  have h1 := unary_beq ((length_list encNat).comp (encSparsePartition_leftVars_polyTime hP))
    (encSparsePartition_scaleS_polyTime hP)
  have h2 := unary_beq ((length_list encNat).comp (encSparsePartition_rightVars_polyTime hP))
    (encSparsePartition_scaleS_polyTime hP)
  have h3 := unary_beq (unary_sub'
    ((length_list encNat).comp (encSparsePartition_freeVars_polyTime hP))
    (encSparseCircuitForm_n_polyTime (encSparsePartition_form_polyTime hP))) (const 0)
  have h4 : ComputableInPolyTime (fun m : BranchMeta =>
      decide (m.par = (mkBranchMeta m.part).par)) encBranchMeta encBool :=
    (encBranchMeta_par_polyTime id').decide_eq' (encBranchMeta_par_polyTime hm)
  have h5 : ComputableInPolyTime (fun m : BranchMeta =>
      decide (m.coordBound = (mkBranchMeta m.part).coordBound)) encBranchMeta encBool :=
    (encBranchMeta_coordBound_polyTime id').decide_eq' (encBranchMeta_coordBound_polyTime hm)
  have h6 : ComputableInPolyTime (fun m : BranchMeta =>
      decide (m.accBound = (mkBranchMeta m.part).accBound)) encBranchMeta encBool :=
    (encBranchMeta_accBound_polyTime id').decide_eq' (encBranchMeta_accBound_polyTime hm)
  have h7 := unary_beq (encBranchMeta_rounds_polyTime id') (encBranchMeta_rounds_polyTime hm)
  have h8 := unary_beq (encBranchMeta_bAcc_polyTime id')
    (binary_size.comp (binary_add' (binary_mul' (const 2) (encBranchMeta_accBound_polyTime id'))
      (const 1)))
  have htopSum (f : SparsePartition → List BottomGate)
      (hf : ComputableInPolyTime f encSparsePartition (encList encBottomGate)) :=
    binary_sum.comp ((map (intBin_natAbs.comp (encBottomGate_topW_polyTime id'))).comp (hf.comp hP))
  have hlhs := binary_add' (binary_add' (htopSum _ (encSparsePartition_crossing_polyTime id'))
    (htopSum _ (encSparsePartition_leftOnly_polyTime id')))
    (htopSum _ (encSparsePartition_rightOnly_polyTime id'))
  have hrhs := htopSum (fun P => P.form.bottomGates)
    (encSparseCircuitForm_bottomGates_polyTime (encSparsePartition_form_polyTime id'))
  have h9 := binary_lt' hlhs (binary_add' hrhs (const 1))
  exact (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) (bool_and' h3 h4))
    (bool_and' (bool_and' h5 h6) (bool_and' h7 h8))) h9).of_enc_eq fun m => by
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [validBranchMeta, Bool.and_eq_true, Function.comp_apply, and_assoc]
      simp only [beq_iff_eq, decide_eq_true_eq, Nat.sub_eq_zero_iff_le, Nat.lt_succ_iff]
      simp only [mkBranchMeta, Function.comp_def]

private theorem computableInPolyTime_leafSortKey :
    ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × DomPoint =>
      leafSortKey q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd encNat (encProd encUnary encUnary)) encDomPoint) encBits := by
  open ComputableInPolyTime in
  let encK := encProd encNat (encProd encUnary encUnary)
  have hb0 : ComputableInPolyTime (fun b : Bool => [!b]) encBool encBits := of_finite _
  have hbit := hb0.comp (encDomPoint_isRed_polyTime (snd encK encDomPoint))
  have hacc := intBin_toNat.comp (intBin_sub'
    (intBin_natCast.comp (fst encK encDomPoint).fst')
    (encDomPoint_acc_polyTime (snd encK encDomPoint)))
  have hmid := bitsLow (fst encK encDomPoint).snd'.fst' hacc
  have hhi := bitsLow (fst encK encDomPoint).snd'.snd'
    (encDomPoint_subId_polyTime (snd encK encDomPoint))
  exact (bitsAppend (bitsAppend hbit hmid) hhi).of_enc_eq fun _ =>
    congrArg encBits (by dsimp only [leafSortKey, Function.comp_apply])

private theorem one_le_branchPotBound (m : BranchMeta) : 1 ≤ branchPotBound m := by
  by_cases hm : validBranchMeta m = true
  · simp only [branchPotBound, hm, ↓reduceIte, potFactor]
    have hpos : 1 ≤ Nat.choose (m.part.scaleS + 1 + m.part.crossing.length + 1)
        (m.part.crossing.length + 1) := Nat.choose_pos (by omega)
    have h1 : 1 ≤ 2 * Nat.choose (m.part.scaleS + 1 + m.part.crossing.length + 1)
        (m.part.crossing.length + 1) - 1 := by omega
    have h2 : 1 ≤ 2 ^ (m.part.scaleS + 1) := Nat.one_le_two_pow
    exact Nat.mul_pos h1 h2
  · simp [branchPotBound, hm]

private theorem two_pow_scaleS_le_branchPotBound (m : BranchMeta)
    (hm : validBranchMeta m = true) :
    2 ^ m.part.scaleS ≤ branchPotBound m := by
  simp only [branchPotBound, hm, ↓reduceIte, potFactor]
  have hpos : 1 ≤ Nat.choose (m.part.scaleS + 1 + m.part.crossing.length + 1)
      (m.part.crossing.length + 1) := Nat.choose_pos (by omega)
  have h1 : 1 ≤ 2 * Nat.choose (m.part.scaleS + 1 + m.part.crossing.length + 1)
      (m.part.crossing.length + 1) - 1 := by omega
  have h2 : 2 ^ m.part.scaleS ≤ 2 ^ (m.part.scaleS + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  exact h2.trans (Nat.le_mul_of_pos_left _ h1)

private theorem branchPotBound_le_pow (m : BranchMeta) :
    branchPotBound m ≤ 2 ^ (2 * m.part.scaleS + m.part.crossing.length + 5) := by
  by_cases hm : validBranchMeta m = true
  · simp only [branchPotBound, hm, ↓reduceIte, potFactor]
    have hch := Nat.choose_le_two_pow (m.part.scaleS + 1 + m.part.crossing.length + 1)
      (m.part.crossing.length + 1)
    have hEq : m.part.scaleS + 1 + m.part.crossing.length + 1 =
        m.part.scaleS + m.part.crossing.length + 2 := by omega
    rw [hEq] at hch ⊢
    have hsub : 2 * Nat.choose (m.part.scaleS + m.part.crossing.length + 2)
        (m.part.crossing.length + 1) - 1 ≤
        2 ^ (m.part.scaleS + m.part.crossing.length + 3) := by
      rw [pow_succ']; omega
    calc _ ≤ 2 ^ (m.part.scaleS + m.part.crossing.length + 3) * 2 ^ (m.part.scaleS + 1) :=
          Nat.mul_le_mul_right _ hsub
      _ = 2 ^ (2 * m.part.scaleS + m.part.crossing.length + 4) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * m.part.scaleS + m.part.crossing.length + 5) :=
          Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [branchPotBound, hm, Bool.false_eq_true, ↓reduceIte]; exact Nat.one_le_two_pow

private theorem validBranchMeta_point_enc_le (m : BranchMeta) (hm : validBranchMeta m = true)
    (t : ℕ) (ht : t ≤ m.rounds) (pts : List DomPoint)
    (hinv : BentleyInv m.par m.rounds m.accBound m.part.crossing.length t pts) :
    (∀ q ∈ pts, (encDomPoint q).length ≤ 100 * ((encBranchMeta m).length + 1) ^ 2) ∧
    (encDomPassParams m.par).length ≤ 10 * ((encBranchMeta m).length + 1) := by
  have hm' := hm
  simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm'
  rcases hm' with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpar⟩, hmCoord⟩, _⟩, hR⟩, _⟩, _⟩
  have hsub_len : m.par.bSub ≤ (encBranchMeta m).length := by
    have h := (encDomPassParams_bSub_length_le m.par).trans (encBranchMeta_par_length_le m)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hcoord_len : m.par.bCoord ≤ (encBranchMeta m).length := by
    have h := (encDomPassParams_bCoord_length_le m.par).trans (encBranchMeta_par_length_le m)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hacc_len : m.accBound.size ≤ (encBranchMeta m).length := by
    rw [← length_encNat_eq_size]; exact encBranchMeta_accBound_length_le m
  have hD_len : m.part.crossing.length ≤ (encBranchMeta m).length :=
    (length_le_length_encList encBottomGate _).trans
      ((encSparsePartition_crossing_length_le m.part).trans (encBranchMeta_part_length_le m))
  have hpar_len : (encDomPassParams m.par).length ≤ (encBranchMeta m).length :=
    encBranchMeta_par_length_le m
  refine ⟨fun q hq => ?_, hpar_len.trans (by omega)⟩
  have hqSub : q.subId.size ≤ m.par.bSub := Nat.size_le.mpr (by
    have h1 := hinv.hsub q hq
    have h4 : 4 ^ t ≤ 2 ^ m.par.bSub := by
      calc 4 ^ t ≤ 4 ^ m.rounds := Nat.pow_le_pow_right (by decide) ht
        _ = 2 ^ (2 * m.rounds) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
        _ = 2 ^ m.par.bSub := by rw [hpar]; simp [domParams, hR]
    exact h1.trans_le h4)
  have hqC : ∀ c ∈ q.coords, c.natAbs.size ≤ m.par.bCoord + 1 := fun c hc => Nat.size_le.mpr (by
    have ⟨hnonneg, hlt⟩ := hinv.hcoord q hq c hc
    have hshift : m.par.coordShift = (m.coordBound : ℤ) := by
      rw [hpar]; simp only [domParams, hmCoord]
    have hbC : m.par.bCoord = (2 * m.coordBound + 1).size := by
      rw [hpar]; simp only [domParams, hmCoord]
    have hcb : m.coordBound < 2 ^ m.par.bCoord := by
      rw [hbC]; exact lt_of_le_of_lt (by omega) (Nat.lt_size_self _)
    have hcabs : c.natAbs ≤ (c + m.par.coordShift).toNat + m.coordBound := by
      rw [hshift] at hnonneg ⊢; omega
    rw [pow_succ]; omega)
  have hqAcc : q.acc.natAbs.size ≤ m.accBound.size :=
    Nat.size_le_size (le_trans (by omega) (hinv.hacc q hq))
  have hlen_pt := length_encDomPoint_le q (hqSub.trans hsub_len) ((hinv.hlen q hq).trans hD_len)
    (fun c hc => (hqC c hc).trans (Nat.add_le_add_right hcoord_len 1)) (hqAcc.trans hacc_len)
  have hW : (encBranchMeta m).length ≤ (encBranchMeta m).length + 1 := Nat.le_succ _
  have hW1 : 1 ≤ ((encBranchMeta m).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hmul : 10 * (encBranchMeta m).length * (2 * ((encBranchMeta m).length + 1) + 3) ≤
      50 * ((encBranchMeta m).length + 1) ^ 2 := by
    have h3 : 2 * ((encBranchMeta m).length + 1) + 3 ≤ 5 * ((encBranchMeta m).length + 1) := by
      omega
    calc 10 * (encBranchMeta m).length * (2 * ((encBranchMeta m).length + 1) + 3)
        ≤ 10 * ((encBranchMeta m).length + 1) * (5 * ((encBranchMeta m).length + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 10 hW) h3
      _ = 50 * ((encBranchMeta m).length + 1) ^ 2 := by ring
  have hWsq : (encBranchMeta m).length + 1 ≤ ((encBranchMeta m).length + 1) ^ 2 :=
    Nat.le_self_pow (by decide) _
  omega

/-- Encoding width parameter for `(m, idx)` inputs to `countBranch`. -/
@[expose] def branchWidth (p : BranchMeta × ℕ) : ℕ :=
  (encBranchMeta p.1).length + (encNat p.2).length + 1

private def branchWidthSq (p : BranchMeta × ℕ) : ℕ :=
  (branchWidth p) ^ 2

private theorem branchWidth_le_branchWidthSq (p : BranchMeta × ℕ) :
    branchWidth p ≤ branchWidthSq p := by
  have h1 : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  dsimp only [branchWidthSq]; nlinarith

private theorem branchWidthSq_pow_le (p : BranchMeta × ℕ) (d : ℕ) :
    (branchWidthSq p + 1) ^ d ≤ 2 ^ d * (branchWidth p) ^ (2 * d) := by
  have h1 : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  have h2 : branchWidthSq p + 1 ≤ 2 * (branchWidth p) ^ 2 := by
    dsimp only [branchWidthSq]; nlinarith
  calc (branchWidthSq p + 1) ^ d ≤ (2 * (branchWidth p) ^ 2) ^ d := Nat.pow_le_pow_left h2 d
    _ = 2 ^ d * ((branchWidth p) ^ 2) ^ d := Nat.mul_pow _ _ _
    _ = 2 ^ d * (branchWidth p) ^ (2 * d) := by rw [← Nat.pow_mul]

private theorem branch_enc_pow_le_linearPolyBox (e d : ℕ) (hed : e ≤ d) :
    (fun p : BranchMeta × ℕ => ((encProd encBranchMeta encNat p).length + 1) ^ e) ≼
      fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d := by
  refine ⟨3 ^ e, fun p => ?_⟩
  have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  have hEnc : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * (branchWidthSq p + 1) := by
    have h1 : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * branchWidth p := by
      dsimp only [branchWidth]; enc_len
    exact h1.trans (Nat.mul_le_mul_left 3 (Nat.le_trans (branchWidth_le_branchWidthSq p)
      (Nat.le_succ _)))
  have hpow : ((encProd encBranchMeta encNat p).length + 1) ^ e ≤
      3 ^ e * (branchWidthSq p + 1) ^ d :=
    (Nat.pow_le_pow_left hEnc e).trans ((Nat.mul_pow 3 (branchWidthSq p + 1) e).le.trans
      (Nat.mul_le_mul_left (3 ^ e)
        (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p)) hed)))
  dsimp only [linearPolyBox]
  calc ((encProd encBranchMeta encNat p).length + 1) ^ e
      ≤ 3 ^ e * (branchWidthSq p + 1) ^ d := hpow
    _ ≤ 3 ^ e * ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ d) :=
        Nat.mul_le_mul_left (3 ^ e)
          (Nat.le_mul_of_pos_left ((branchWidthSq p + 1) ^ d) (Nat.succ_pos (branchPotBound p.1)))
    _ ≤ 3 ^ e * ((encProd encBranchMeta encNat p).length +
          (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ d + 1) :=
        Nat.mul_le_mul_left (3 ^ e)
          ((Nat.le_add_left ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ d)
            (encProd encBranchMeta encNat p).length).trans (Nat.le_succ _))

private theorem computableInO_polyTime_box {α : Type} {encA : α ↪ List Bool}
    {f : BranchMeta × ℕ → α}
    (hf : ComputableInPolyTime f (encProd encBranchMeta encNat) encA) :
    ∃ d, ComputableInO f (encProd encBranchMeta encNat) encA
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  obtain ⟨d, hd⟩ := hf.exists_computableInO_pow
  have hb := branch_enc_pow_le_linearPolyBox d d le_rfl
  exact ⟨d, hd.weaken hb hb⟩

private theorem filteredMasks_len_bounds {varsFn : SparsePartition → List ℕ}
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length) (p : BranchMeta × ℕ) :
    let n := if validBranchMeta p.1 then (varsFn p.1.part).length else 0
    n ≤ branchWidthSq p ∧ 2 ^ n ≤ branchPotBound p.1 := by
  intro n
  have hbw := branchWidth_le_branchWidthSq p
  refine ⟨?_, ?_⟩
  · dsimp only [n, branchWidth] at hbw ⊢
    split_ifs
    · exact (hle p.1).trans (by omega)
    · exact Nat.zero_le _
  · dsimp only [n]
    by_cases hv : validBranchMeta p.1 = true
    · simp only [hv, ↓reduceIte, hspec p.1 hv]
      exact two_pow_scaleS_le_branchPotBound p.1 hv
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, pow_zero]
      exact one_le_branchPotBound p.1

private theorem computableInO_masks_box {varsFn : SparsePartition → List ℕ}
    (hvars : ComputableInPolyTime varsFn encSparsePartition (encList encNat))
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length) :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        allMasks (if validBranchMeta p.1 then (varsFn p.1.part).length else 0))
      (encProd encBranchMeta encNat) (encList encBits)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  let lenFn (p : BranchMeta × ℕ) : ℕ :=
    if validBranchMeta p.1 then (varsFn p.1.part).length else 0
  have hlenPT : ComputableInPolyTime lenFn (encProd encBranchMeta encNat) encNat :=
    ComputableInPolyTime.ite (computableInPolyTime_validBranchMeta.comp (fst encBranchMeta encNat))
      (unary_to_binary.comp ((length_list encNat).comp
        (hvars.comp (encBranchMeta_part_polyTime (fst encBranchMeta encNat)))))
      (const 0)
  obtain ⟨dL, io_len⟩ := hlenPT.exists_computableInO_pow
  obtain ⟨dM, io_masks⟩ := computableInO_allMasks
  let D := max dL dM
  refine ⟨D, (io_masks.comp io_len).weaken ⟨3 ^ D + 1, fun p => ?_⟩
    ⟨3 ^ D + 1, fun p => ?_⟩⟩
  all_goals
    dsimp only [linearPolyBox]
    have hEnc : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * branchWidth p := by
      dsimp only [branchWidth]; enc_len
    have hbw := branchWidth_le_branchWidthSq p
    have hPowL : ((encProd encBranchMeta encNat p).length + 1) ^ dL ≤
        3 ^ D * (branchWidthSq p + 1) ^ D :=
      (Nat.pow_le_pow_left (hEnc.trans (Nat.mul_le_mul_left 3 (hbw.trans (Nat.le_succ _))))
        dL).trans
        ((Nat.mul_pow 3 (branchWidthSq p + 1) dL).le.trans
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
            (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p)) (le_max_left _ _))))
    obtain ⟨hlen_le, htwo⟩ := filteredMasks_len_bounds hspec hle p
    have hPowM : 2 ^ lenFn p * (lenFn p + 1) ^ dM ≤
        branchPotBound p.1 * (branchWidthSq p + 1) ^ D :=
      Nat.mul_le_mul htwo
        ((Nat.pow_le_pow_left (Nat.add_le_add_right hlen_le 1) dM).trans
          (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p)) (le_max_right _ _)))
    have hA : ((encProd encBranchMeta encNat p).length + 1) ^ dL ≤
        3 ^ D * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) D :=
      hPowL.trans (Nat.mul_le_mul_left (3 ^ D)
        ((Nat.le_mul_of_pos_left ((branchWidthSq p + 1) ^ D)
          (Nat.succ_pos (branchPotBound p.1))).trans
          (Nat.le_add_left ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ D)
            (encProd encBranchMeta encNat p).length)))
    have hB : 2 ^ lenFn p * (lenFn p + 1) ^ dM ≤
        linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) D :=
      hPowM.trans ((Nat.mul_le_mul_right ((branchWidthSq p + 1) ^ D)
          (Nat.le_succ (branchPotBound p.1))).trans
        (Nat.le_add_left ((branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ D)
          (encProd encBranchMeta encNat p).length))
    calc ((encProd encBranchMeta encNat p).length + 1) ^ dL +
          2 ^ lenFn p * (lenFn p + 1) ^ dM
        ≤ 3 ^ D * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D +
          linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D := Nat.add_le_add hA hB
      _ = (3 ^ D + 1) * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D := by ring
      _ ≤ (3 ^ D + 1) * (linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D + 1) :=
          Nat.mul_le_mul_left (3 ^ D + 1) (Nat.le_succ _)

private theorem computableInO_filteredMasks_box {varsFn : SparsePartition → List ℕ}
    (hvars : ComputableInPolyTime varsFn encSparsePartition (encList encNat))
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length) :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else [])
      (encProd encBranchMeta encNat) (encList encBits)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  obtain ⟨dM, io_masks⟩ := computableInO_masks_box hvars hspec hle
  obtain ⟨_, io_val⟩ := computableInO_polyTime_box
    (computableInPolyTime_validBranchMeta.comp (ComputableInPolyTime.fst encBranchMeta encNat))
  have hP_sz : (fun p : BranchMeta × ℕ => (encBool (validBranchMeta p.1)).length) ≼
      branchWidthSq := ⟨2, fun p => by
    have h1 := encBool_length_le_two (validBranchMeta p.1)
    have hbw := branchWidth_le_branchWidthSq p
    dsimp only [branchWidth] at hbw
    dsimp only; omega⟩
  have hL_len : (fun p : BranchMeta × ℕ =>
      (allMasks (if validBranchMeta p.1 then (varsFn p.1.part).length else 0)).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    dsimp only
    rw [length_allMasks]
    have := (filteredMasks_len_bounds hspec hle p).2
    omega⟩
  have hL_mem : ∃ c, ∀ p : BranchMeta × ℕ,
      ∀ bs ∈ allMasks (if validBranchMeta p.1 then (varsFn p.1.part).length else 0),
        (encBits bs).length ≤ c * (branchWidthSq p + 1) := ⟨1, fun p bs hbs => by
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨j, _, rfl⟩ := hbs
    rw [encBits_apply, length_lowBits]
    have := (filteredMasks_len_bounds hspec hle p).1
    omega⟩
  obtain ⟨dF, io_filt⟩ := computableInO_streamFilterWith_box io_val io_masks
    (ComputableInPolyTime.fst encBool encBits) hP_sz hL_len hL_mem
  refine ⟨dF, io_filt.of_enc_eq fun p => congrArg (encList encBits) ?_⟩
  by_cases hv : validBranchMeta p.1 = true <;> simp [hv]

private theorem computableInO_initHalf {varsFn : SparsePartition → List ℕ}
    {ptFn : (SparsePartition × List Bool) × List Bool → DomPoint}
    (hvars : ComputableInPolyTime varsFn encSparsePartition (encList encNat))
    (hspec : ∀ m, validBranchMeta m = true → (varsFn m.part).length = m.part.scaleS)
    (hle : ∀ m, (varsFn m.part).length ≤ (encBranchMeta m).length)
    (hpt : ComputableInPolyTime ptFn
      (encProd (encProd encSparsePartition encBits) encBits) encDomPoint) :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        (if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else []).map
          fun bs => ptFn ((p.1.part, BitString.lowBits p.1.part.freeVars.length p.2), bs))
      (encProd encBranchMeta encNat) (encList encDomPoint)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  have hP := encBranchMeta_part_polyTime (fst encBranchMeta encNat)
  have hctxPT := hP.prod
    (bitsLow ((length_list encNat).comp (encSparsePartition_freeVars_polyTime hP))
      (snd encBranchMeta encNat))
  obtain ⟨_, io_ctx⟩ := computableInO_polyTime_box hctxPT
  obtain ⟨_, io_masks⟩ := computableInO_filteredMasks_box hvars hspec hle
  have hP_sz : (fun p : BranchMeta × ℕ =>
      (encProd encSparsePartition encBits
        (p.1.part, BitString.lowBits p.1.part.freeVars.length p.2)).length) ≼ branchWidthSq :=
    ⟨10, fun p => by
    have h1 : (encSparsePartition p.1.part).length ≤ (encBranchMeta p.1).length :=
      encBranchMeta_part_length_le p.1
    have h2 : p.1.part.freeVars.length ≤ (encBranchMeta p.1).length :=
      (length_le_length_encList encNat _).trans
        ((encSparsePartition_freeVars_length_le p.1.part).trans h1)
    have hbw := branchWidth_le_branchWidthSq p
    dsimp only [branchWidth] at hbw
    simp only [length_encProd, encBits_apply, length_lowBits]; omega⟩
  have hL_len : (fun p : BranchMeta × ℕ =>
      (if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else []).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    by_cases hv : validBranchMeta p.1 = true
    · simp only [hv, ↓reduceIte, length_allMasks, hspec p.1 hv]
      have h2 := two_pow_scaleS_le_branchPotBound p.1 hv
      omega
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      exact Nat.zero_le _⟩
  have hL_mem : ∃ c, ∀ p : BranchMeta × ℕ,
      ∀ bs ∈ (if validBranchMeta p.1 then allMasks (varsFn p.1.part).length else []),
        (encBits bs).length ≤ c * (branchWidthSq p + 1) := ⟨1, fun p bs hbs => by
    by_cases hv : validBranchMeta p.1 = true
    · simp only [hv, ↓reduceIte, allMasks_eq, List.mem_map] at hbs
      obtain ⟨j, _, rfl⟩ := hbs
      have hbw := branchWidth_le_branchWidthSq p
      rw [encBits_apply, length_lowBits]
      dsimp only [branchWidth] at hbw
      exact (hle p.1).trans (by omega)
    · simp [hv] at hbs⟩
  exact computableInO_streamMapWith_box io_ctx io_masks hpt hP_sz hL_len hL_mem

private theorem computableInO_initPoints :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        if validBranchMeta p.1 then
          (p.1.par, initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
        else (default, []))
      (encProd encBranchMeta encNat) (encProd encDomPassParams (encList encDomPoint))
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  obtain ⟨_, io_par⟩ := computableInO_polyTime_box (ComputableInPolyTime.ite
    (computableInPolyTime_validBranchMeta.comp (fst encBranchMeta encNat))
    (encBranchMeta_par_polyTime (fst encBranchMeta encNat)) (const default))
  obtain ⟨_, io_red⟩ := computableInO_initHalf (encSparsePartition_leftVars_polyTime id')
    (fun m hm => by
      simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.1.1.1.1.1.1.1.1)
    (fun m => (length_le_length_encList encNat _).trans
      ((encSparsePartition_leftVars_length_le m.part).trans (encBranchMeta_part_length_le m)))
    computableInPolyTime_redPoint
  obtain ⟨_, io_blue⟩ := computableInO_initHalf (encSparsePartition_rightVars_polyTime id')
    (fun m hm => by
      simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.1.1.1.1.1.1.1.2)
    (fun m => (length_le_length_encList encNat _).trans
      ((encSparsePartition_rightVars_length_le m.part).trans (encBranchMeta_part_length_le m)))
    computableInPolyTime_bluePoint
  refine ⟨_, (computableInO_prod_box io_par (computableInO_append_box io_red io_blue)).of_enc_eq
    fun p => congrArg (encProd encDomPassParams (encList encDomPoint)) ?_⟩
  by_cases hv : validBranchMeta p.1 = true
  · simp only [Function.comp_apply, hv, ↓reduceIte, initPoints]
  · simp only [Function.comp_apply, hv, Bool.false_eq_true, ↓reduceIte, List.map_nil,
      List.append_nil]

private theorem valid_traj_bounds (p : BranchMeta × ℕ) (hm : validBranchMeta p.1 = true)
    (t : ℕ) (ht : t ≤ p.1.rounds) :
    let pts := (bentleyPass p.1.par)^[t]
      (initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
    pts.length ≤ branchPotBound p.1 ∧
    passScale p.1.par pts ≤ 200 * (branchWidth p) ^ 2 ∧
    (∀ q ∈ pts, (encDomPoint q).length ≤ 100 * (branchWidth p) ^ 2) ∧
    (encProd encDomPassParams (encList encDomPoint) (p.1.par, pts)).length ≤
      (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := by
  have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  obtain ⟨hbSub, hinv0⟩ :=
    validBranchMeta_bentleyInv p.1 hm (BitString.lowBits p.1.part.freeVars.length p.2)
  obtain ⟨_, hinv, hpot⟩ := bentleyPass_iterate_spec p.1.par (fun _ _ => true) p.1.rounds
    p.1.accBound p.1.part.crossing.length hbSub _ hinv0 t ht
  set pts := (bentleyPass p.1.par)^[t]
    (initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
  have hlen : pts.length ≤ branchPotBound p.1 :=
    (length_le_totalPot hinv.hsub).trans
      (hpot.trans (totalPot_init_eq_branchPotBound p.1 hm _).le)
  obtain ⟨hpts_enc, hpar_enc⟩ := validBranchMeta_point_enc_le p.1 hm t ht pts hinv
  have hmW : (encBranchMeta p.1).length + 1 ≤ branchWidth p := by
    dsimp only [branchWidth]; omega
  have hpts_W : ∀ q ∈ pts, (encDomPoint q).length ≤ 100 * (branchWidth p) ^ 2 := fun q hq =>
    (hpts_enc q hq).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmW 2))
  have hpar_W : (encDomPassParams p.1.par).length ≤ 10 * branchWidth p :=
    hpar_enc.trans (Nat.mul_le_mul_left _ hmW)
  have hsz : Nat.size (pts.length + 1) ≤ 10 * branchWidth p := by
    have hlt : pts.length + 1 < 2 ^ (2 * p.1.part.scaleS + p.1.part.crossing.length + 6) := by
      have hlen_b := hlen.trans (branchPotBound_le_pow p.1)
      have hge2 : 2 ≤ 2 ^ (2 * p.1.part.scaleS + p.1.part.crossing.length + 5) :=
        Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega : 1 ≤ 2 * p.1.part.scaleS + p.1.part.crossing.length + 5)
      rw [pow_succ]; omega
    have hs1 : p.1.part.scaleS ≤ (encBranchMeta p.1).length := by
      have h := (encSparsePartition_scaleS_length_le p.1.part).trans
        (encBranchMeta_part_length_le p.1)
      simpa only [encUnary_apply, List.length_replicate] using h
    have hd1 : p.1.part.crossing.length ≤ (encBranchMeta p.1).length :=
      (length_le_length_encList encBottomGate _).trans
        ((encSparsePartition_crossing_length_le p.1.part).trans (encBranchMeta_part_length_le p.1))
    exact (Nat.size_le.mpr hlt).trans (by dsimp only [branchWidth]; omega)
  have hmax : listMax (fun q => (encDomPoint q).length) pts ≤ 100 * (branchWidth p) ^ 2 :=
    listMax_le hpts_W
  have hbw2 : 1 ≤ (branchWidth p) ^ 2 := Nat.one_le_pow 2 _ hbw
  have hbw_sq : branchWidth p ≤ (branchWidth p) ^ 2 := branchWidth_le_branchWidthSq p
  have hlist_enc : (encList encDomPoint pts).length ≤
      branchPotBound p.1 * (201 * (branchWidth p) ^ 2) := by
    have hb2 : 2 * (100 * (branchWidth p) ^ 2) + 1 ≤ 201 * (branchWidth p) ^ 2 := by omega
    exact (length_encList_le encDomPoint pts hpts_W).trans (Nat.mul_le_mul hlen hb2)
  refine ⟨hlen, ?_, hpts_W, ?_⟩
  · dsimp only [passScale]; omega
  · simp only [length_encProd]
    have h1 : 2 * (encDomPassParams p.1.par).length + 1 ≤ 100 * (branchWidth p) ^ 2 := by omega
    calc 2 * (encDomPassParams p.1.par).length + 1 + (encList encDomPoint pts).length
        ≤ branchPotBound p.1 * (201 * (branchWidth p) ^ 2) + 100 * (branchWidth p) ^ 2 := by omega
      _ ≤ (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

private theorem inner_traj_bounds (p : BranchMeta × ℕ) (t : ℕ)
    (ht : t ≤ if validBranchMeta p.1 then p.1.rounds else 0) :
    let init : DomPassParams × List DomPoint :=
      if validBranchMeta p.1 then
        (p.1.par, initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
      else (default, [])
    let st := (fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[t] init
    st.2.length ≤ branchPotBound p.1 ∧
    passScale st.1 st.2 ≤ 200 * (branchWidth p) ^ 2 ∧
    (∀ q ∈ st.2, (encDomPoint q).length ≤ 100 * (branchWidth p) ^ 2) ∧
    (encProd encDomPassParams (encList encDomPoint) st).length ≤
      (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := by
  intro init st
  by_cases hm : validBranchMeta p.1 = true
  · have hst : st = (p.1.par, (bentleyPass p.1.par)^[t]
        (initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))) := by
      simp only [st, init, hm, ↓reduceIte, step_iterate_eq]
    rw [hst]
    exact valid_traj_bounds p hm t (by simpa only [hm, ↓reduceIte] using ht)
  · have ht0 : t = 0 := by simp only [hm, Bool.false_eq_true, ↓reduceIte] at ht; omega
    have hst : st = (default, []) := by
      simp only [st, init, hm, Bool.false_eq_true, ↓reduceIte, ht0, Function.iterate_zero_apply]
    have hdef0 : (default : DomPassParams) = ⟨[], 0, 0, 0⟩ := rfl
    have hpar0 : (encDomPassParams default).length ≤ 10 := by
      have h0 := length_encDomPassParams_le default
      rw [hdef0] at h0 ⊢
      enc_len [Int.natAbs_zero, Nat.size_zero] at h0
    have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
    have hbw2 : 1 ≤ (branchWidth p) ^ 2 := Nat.one_le_pow 2 _ hbw
    have hpot1 := one_le_branchPotBound p.1
    rw [hst]
    refine ⟨by
        simp only [branchPotBound, hm, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega,
      ?_, fun _ hq => absurd hq List.not_mem_nil, ?_⟩
    · dsimp only [passScale, listMax]
      rw [List.map_nil, List.foldr_nil, Nat.add_zero]
      have hsz1 : (([] : List DomPoint).length + 1).size = 1 := by decide
      rw [hsz1]; omega
    · simp only [length_encProd, encList_nil, List.length_nil]
      calc 2 * (encDomPassParams default).length + 1 + 0 ≤ 21 := by omega
        _ ≤ 1 * (1000 * 1) := by decide
        _ ≤ (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) :=
            Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul_left 1000 hbw2)

private theorem runBentleyBranch_loop_le (dN dI dP : ℕ) (p : BranchMeta × ℕ) :
    let n := if validBranchMeta p.1 then p.1.rounds else 0
    let R := (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1)
    let B := 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1)
    let D := max (max dN dI) (max dP 2 + 1)
    n + 1 ≤ 3 * (branchWidthSq p + 1) ∧
    (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      6 * (1000 + 2 * 200 ^ dP + 1009) * linearPolyBox (encProd encBranchMeta encNat p).length
        (branchPotBound p.1) (branchWidthSq p) D := by
  intro n R B D
  have hbw := branchWidth_le_branchWidthSq p
  have hW1 : 1 ≤ branchWidthSq p + 1 := Nat.succ_pos _
  have hn_le : n + 1 ≤ 3 * (branchWidthSq p + 1) := by
    dsimp only [n]
    by_cases hv : validBranchMeta p.1 = true
    · simp only [hv, ↓reduceIte]
      have hv' := hv
      simp only [validBranchMeta, Bool.and_eq_true, decide_eq_true_eq] at hv'
      have hR := hv'.1.1.2
      have hs : p.1.part.scaleS ≤ (encBranchMeta p.1).length := by
        have h := (encSparsePartition_scaleS_length_le p.1.part).trans
          (encBranchMeta_part_length_le p.1)
        simpa only [encUnary_apply, List.length_replicate] using h
      have hd : p.1.part.crossing.length ≤ (encBranchMeta p.1).length :=
        (length_le_length_encList encBottomGate _).trans
          ((encSparsePartition_crossing_length_le p.1.part).trans
            (encBranchMeta_part_length_le p.1))
      dsimp only [branchWidth] at hbw; omega
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]; omega
  have hlenN : (encNat n).length + 1 ≤ 3 * (branchWidthSq p + 1) :=
    (Nat.add_le_add_right (length_encNat_le_self n) 1).trans hn_le
  have hR_le : R ≤ (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) *
      (branchWidthSq p + 1) ^ (max dP 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
  have hB_le : B ≤ 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2) :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hNsq : ((encNat n).length + 1) ^ 2 ≤
      9 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2) := by
    have h1 := (Nat.pow_le_pow_left hlenN 2).trans_eq (Nat.mul_pow 3 (branchWidthSq p + 1) 2)
    rw [show (3 : ℕ) ^ 2 = 9 by decide] at h1
    have h2 : 9 * (branchWidthSq p + 1) ^ (max dP 2) ≤
        9 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2) := by
      calc 9 * (branchWidthSq p + 1) ^ (max dP 2)
          = 9 * 1 * (branchWidthSq p + 1) ^ (max dP 2) := by rw [mul_one]
        _ ≤ 9 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 (Nat.succ_pos _))
    exact (h1.trans (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right hW1 (le_max_right _ _)))).trans h2
  have hsum : R + B + ((encNat n).length + 1) ^ 2 ≤
      (1000 + 2 * 200 ^ dP + 1009) * (branchPotBound p.1 + 1) *
        (branchWidthSq p + 1) ^ (max dP 2) :=
    (Nat.add_le_add (Nat.add_le_add hR_le hB_le) hNsq).trans_eq (by ring)
  refine ⟨hn_le, ?_⟩
  have hmul : (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      3 * (1000 + 2 * 200 ^ dP + 1009) * (branchPotBound p.1 + 1) *
        (branchWidthSq p + 1) ^ (max dP 2 + 1) :=
    (Nat.mul_le_mul hn_le hsum).trans_eq (by rw [pow_succ]; ring)
  have h1 : (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 2 + 1) ≤
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_right _ _))).trans
      (Nat.le_add_left _ _)
  rw [mul_assoc (3 * (1000 + 2 * 200 ^ dP + 1009))] at hmul
  exact (hmul.trans (Nat.mul_le_mul_left _ h1)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

private theorem runBentleyBranch_bounds_le (dN dI dP : ℕ) (p : BranchMeta × ℕ) :
    let n := if validBranchMeta p.1 then p.1.rounds else 0
    let R := (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1)
    let B := 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1)
    let D := max (max dN dI) (max dP 2 + 1)
    let C := 2 * (3 ^ dN + 6 * (1000 + 2 * 200 ^ dP + 1009) + 10)
    ((encProd encBranchMeta encNat p).length + 1) ^ dN +
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dI + (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D ∧
    ((encProd encBranchMeta encNat p).length + 1) ^ dN +
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dI + R + B + (encNat n).length ≤
      C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D := by
  intro n R B D C
  have hbw := branchWidth_le_branchWidthSq p
  have hW1 : 1 ≤ branchWidthSq p + 1 := Nat.succ_pos _
  obtain ⟨_, hloop⟩ := runBentleyBranch_loop_le dN dI dP p
  have hEnc : ((encProd encBranchMeta encNat p).length + 1) ^ dN ≤
      3 ^ dN * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D := by
    have h1 : (encProd encBranchMeta encNat p).length + 1 ≤ 3 * (branchWidthSq p + 1) := by
      dsimp only [branchWidth] at hbw; enc_len
    have h2 := (Nat.pow_le_pow_left h1 dN).trans ((Nat.mul_pow _ _ _).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega : dN ≤ D))))
    dsimp only [linearPolyBox]
    exact h2.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left ((branchWidthSq p + 1) ^ D)
        (Nat.succ_pos (branchPotBound p.1))).trans (Nat.le_add_left _ _)))
  have hI : linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
      (branchWidthSq p) dI ≤
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D := linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
  have hgoal1 : ((encProd encBranchMeta encNat p).length + 1) ^ dN +
      linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dI + (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) ≤
      C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) D := by
    calc _ ≤ 3 ^ dN * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
              (branchWidthSq p) D +
            1 * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
              (branchWidthSq p) D +
            6 * (1000 + 2 * 200 ^ dP + 1009) * linearPolyBox (encProd encBranchMeta encNat p).length
              (branchPotBound p.1) (branchWidthSq p) D := by
          rw [one_mul]; exact Nat.add_le_add (Nat.add_le_add hEnc hI) hloop
      _ = (3 ^ dN + 1 + 6 * (1000 + 2 * 200 ^ dP + 1009)) *
            linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
              (branchWidthSq p) D := by ring
      _ ≤ C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) D := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  have hRBn : R + B + (encNat n).length ≤ (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) :=
    (Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  refine ⟨hgoal1, ?_⟩
  calc ((encProd encBranchMeta encNat p).length + 1) ^ dN +
        linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) dI + R + B + (encNat n).length
      = ((encProd encBranchMeta encNat p).length + 1) ^ dN +
          linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) dI + (R + B + (encNat n).length) := by ring
    _ ≤ ((encProd encBranchMeta encNat p).length + 1) ^ dN +
          linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) dI + (n + 1) * (R + B + ((encNat n).length + 1) ^ 2) :=
        Nat.add_le_add_left hRBn
          (((encProd encBranchMeta encNat p).length + 1) ^ dN +
            linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
              (branchWidthSq p) dI)
    _ ≤ C * linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) D := hgoal1

private theorem runBentleyBranch_step_le (dP : ℕ) (p : BranchMeta × ℕ) (k : ℕ)
    (hk : k ≤ if validBranchMeta p.1 then p.1.rounds else 0) :
    let init : DomPassParams × List DomPoint :=
      if validBranchMeta p.1 then
        (p.1.par, initPoints p.1.part (BitString.lowBits p.1.part.freeVars.length p.2))
      else (default, [])
    let st := (fun q : DomPassParams × List DomPoint => (q.1, bentleyPass q.1 q.2))^[k] init
    (encProd encDomPassParams (encList encDomPoint) st).length +
      (st.2.length + 1) * (passScale st.1 st.2) ^ dP ≤
      (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) *
        (branchWidthSq p + 1) ^ (max dP 1) := by
  intro init st
  obtain ⟨hlen, hps, _, henc⟩ := inner_traj_bounds p k hk
  have h1 : passScale st.1 st.2 ≤ 200 * (branchWidthSq p + 1) :=
    hps.trans (by dsimp only [branchWidthSq]; omega)
  have h2 : (passScale st.1 st.2) ^ dP ≤ 200 ^ dP * (branchWidthSq p + 1) ^ (max dP 1) :=
    (Nat.pow_le_pow_left h1 dP).trans ((Nat.mul_pow _ _ _).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos (branchWidthSq p))
        (le_max_left _ _))))
  have h3 : (encProd encDomPassParams (encList encDomPoint) st).length ≤
      1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) := by
    dsimp only [branchWidthSq]
    have h2W : (branchWidth p) ^ 2 ≤ ((branchWidth p) ^ 2 + 1) ^ (max dP 1) :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by omega : max dP 1 ≠ 0) _)
    calc (encProd encDomPassParams (encList encDomPoint) st).length
        ≤ (branchPotBound p.1 + 1) * (1000 * (branchWidth p) ^ 2) := henc
      _ = 1000 * (branchPotBound p.1 + 1) * (branchWidth p) ^ 2 := by ring
      _ ≤ 1000 * (branchPotBound p.1 + 1) * ((branchWidth p) ^ 2 + 1) ^ (max dP 1) :=
          Nat.mul_le_mul_left _ h2W
  have hst2 : (st.2.length + 1) * (passScale st.1 st.2) ^ dP ≤
      2 * 200 ^ dP * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) := by
    have hst1 : st.2.length + 1 ≤ 2 * (branchPotBound p.1 + 1) :=
      (Nat.add_le_add_right hlen 1).trans (Nat.le_mul_of_pos_left _ (by decide))
    calc (st.2.length + 1) * (passScale st.1 st.2) ^ dP
        ≤ (2 * (branchPotBound p.1 + 1)) * (200 ^ dP * (branchWidthSq p + 1) ^ (max dP 1)) :=
          Nat.mul_le_mul hst1 h2
      _ = 2 * 200 ^ dP * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) := by ring
  calc (encProd encDomPassParams (encList encDomPoint) st).length +
        (st.2.length + 1) * (passScale st.1 st.2) ^ dP
      ≤ 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) +
        2 * 200 ^ dP * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1) :=
          Nat.add_le_add h3 hst2
    _ = (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) *
          (branchWidthSq p + 1) ^ (max dP 1) := by ring

private theorem computableInO_runBentleyBranch :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ => runBentleyBranch p.1 p.2)
      (encProd encBranchMeta encNat) (encList encDomPoint)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInPolyTime in
  have hnPT : ComputableInPolyTime (fun p : BranchMeta × ℕ =>
      if validBranchMeta p.1 then p.1.rounds else 0) (encProd encBranchMeta encNat) encNat :=
    ComputableInPolyTime.ite (computableInPolyTime_validBranchMeta.comp (fst encBranchMeta encNat))
      (unary_to_binary.comp (encBranchMeta_rounds_polyTime (fst encBranchMeta encNat))) (const 0)
  obtain ⟨dN, io_n⟩ := hnPT.exists_computableInO_pow
  obtain ⟨dI, io_init⟩ := computableInO_initPoints
  obtain ⟨dP, io_pass⟩ := computableInO_bentleyPass
  have io_step := (ComputableInO.fst encDomPassParams (encList encDomPoint)).prod io_pass
  let R (p : BranchMeta × ℕ) :=
    (1000 + 2 * 200 ^ dP) * (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ (max dP 1)
  let B (p : BranchMeta × ℕ) := 1000 * (branchPotBound p.1 + 1) * (branchWidthSq p + 1)
  have hiter := ComputableInO.iterate io_n io_init io_step (R := R) (Q := R) (B := B)
    (fun p k hk => runBentleyBranch_step_le dP p k hk)
    (fun p k hk => runBentleyBranch_step_le dP p k hk)
    (fun p k hk => by
      have henc := (inner_traj_bounds p k hk).2.2.2
      dsimp only [B, branchWidthSq]
      have hW2 : (branchWidth p) ^ 2 ≤ (branchWidth p) ^ 2 + 1 := Nat.le_succ _
      exact henc.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1000 hW2)).trans_eq
        (by ring)))
  let D := max (max dN dI) (max dP 2 + 1)
  let C := 2 * (3 ^ dN + 6 * (1000 + 2 * 200 ^ dP + 1009) + 10)
  exact ⟨D, (ComputableInO.snd' hiter).weaken
    ⟨C, fun p => (runBentleyBranch_bounds_le dN dI dP p).1.trans
      (Nat.mul_le_mul_left C (Nat.le_succ _))⟩
    ⟨C, fun p => (runBentleyBranch_bounds_le dN dI dP p).2.trans
      (Nat.mul_le_mul_left C (Nat.le_succ _))⟩⟩

private theorem leafSort_keyed_mem_bound (p : BranchMeta × ℕ)
    {r : List Bool × DomPoint}
    (hr : r ∈ (runBentleyBranch p.1 p.2).map fun q =>
      (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q)) :
    (encProd encBits encDomPoint r).length ≤ 250 * (branchWidthSq p + 1) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have hq_len := (inner_traj_bounds p _ le_rfl).2.2.1 q hq
  have hk_len : (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q).length ≤
      3 * branchWidth p := by
    have h1 : p.1.bAcc ≤ (encBranchMeta p.1).length := by
      have h := encBranchMeta_bAcc_length_le p.1
      simpa only [encUnary_apply, List.length_replicate] using h
    have h2 : p.1.par.bSub ≤ (encBranchMeta p.1).length := by
      have h := (encDomPassParams_bSub_length_le p.1.par).trans (encBranchMeta_par_length_le p.1)
      simpa only [encUnary_apply, List.length_replicate] using h
    simp only [leafSortKey, List.length_append, List.length_cons, List.length_nil, length_lowBits]
    dsimp only [branchWidth]; omega
  have hbw := branchWidth_le_branchWidthSq p
  dsimp only [branchWidthSq]
  simp only [length_encProd, encBits_apply]
  nlinarith [hq_len, hk_len, hbw]

private theorem leafSort_key_sz :
    (fun p : BranchMeta × ℕ => (encProd encNat (encProd encUnary encUnary)
      (p.1.accBound, p.1.bAcc, p.1.par.bSub)).length) ≼ branchWidthSq := ⟨5, fun p => by
  have h1 : (encNat p.1.accBound).length ≤ (encBranchMeta p.1).length :=
    encBranchMeta_accBound_length_le p.1
  have h2 : (encUnary p.1.bAcc).length ≤ (encBranchMeta p.1).length :=
    encBranchMeta_bAcc_length_le p.1
  have h3 : (encUnary p.1.par.bSub).length ≤ (encBranchMeta p.1).length :=
    (encDomPassParams_bSub_length_le p.1.par).trans (encBranchMeta_par_length_le p.1)
  have hbw := branchWidth_le_branchWidthSq p
  dsimp only [branchWidth] at hbw
  simp only [length_encProd]; nlinarith⟩

private theorem leafSort_b_le :
    (fun p : BranchMeta × ℕ => 1 + p.1.bAcc + p.1.par.bSub) ≼ branchWidthSq := ⟨4, fun p => by
  have h1 : p.1.bAcc ≤ (encBranchMeta p.1).length := by
    have h := encBranchMeta_bAcc_length_le p.1
    simpa only [encUnary_apply, List.length_replicate] using h
  have h2 : p.1.par.bSub ≤ (encBranchMeta p.1).length := by
    have h := (encDomPassParams_bSub_length_le p.1.par).trans (encBranchMeta_par_length_le p.1)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hlt : 1 + p.1.bAcc + p.1.par.bSub ≤ 4 * branchWidth p := by
    dsimp only [branchWidth]; omega
  exact hlt.trans (Nat.mul_le_mul_left 4 ((branchWidth_le_branchWidthSq p).trans (Nat.le_succ _)))⟩

private theorem computableInO_leafSort :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ =>
        (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub)
          ((runBentleyBranch p.1 p.2).map fun q =>
            (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd)
      (encProd encBranchMeta encNat) (encList encDomPoint)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d)
      (fun p => linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) d) := by
  open ComputableInO in
  obtain ⟨dRun, io_run⟩ := computableInO_runBentleyBranch
  obtain ⟨dK, io_keyP⟩ := computableInO_polyTime_box (by
    open ComputableInPolyTime in
    exact (encBranchMeta_accBound_polyTime (fst encBranchMeta encNat)).prod
      ((encBranchMeta_bAcc_polyTime (fst encBranchMeta encNat)).prod
        (encDomPassParams_bSub_polyTime (encBranchMeta_par_polyTime (fst encBranchMeta encNat)))))
  obtain ⟨dB, io_bits⟩ := computableInO_polyTime_box (by
    open ComputableInPolyTime in
    exact unary_to_binary.comp (unary_add' (unary_add' (const 1)
      (encBranchMeta_bAcc_polyTime (fst encBranchMeta encNat)))
      (encDomPassParams_bSub_polyTime (encBranchMeta_par_polyTime (fst encBranchMeta encNat)))))
  have hRun_len : (fun p : BranchMeta × ℕ => (runBentleyBranch p.1 p.2).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    dsimp only; rw [one_mul]; exact (inner_traj_bounds p _ le_rfl).1.trans (Nat.le_succ _)⟩
  have hRun_mem : ∃ c, ∀ p : BranchMeta × ℕ, ∀ q ∈ runBentleyBranch p.1 p.2,
      (encDomPoint q).length ≤ c * (branchWidthSq p + 1) := ⟨100, fun p q hq => by
    have := (inner_traj_bounds p _ le_rfl).2.2.1 q hq
    dsimp only [branchWidthSq]; nlinarith⟩
  obtain ⟨dKey, io_keyed⟩ := computableInO_streamMapWith_box io_keyP io_run
    (computableInPolyTime_leafSortKey.prod
      (ComputableInPolyTime.snd (encProd encNat (encProd encUnary encUnary)) encDomPoint))
    leafSort_key_sz hRun_len hRun_mem
  have hEncIn : (fun p : BranchMeta × ℕ => (encProd encBranchMeta encNat p).length) ≼
      fun p => (encProd encBranchMeta encNat p).length := BigOLe.of_le fun _ => le_rfl
  have hKey_len : (fun p : BranchMeta × ℕ =>
      ((runBentleyBranch p.1 p.2).map fun q =>
        (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q)).length) ≼
      fun p => branchPotBound p.1 := by simpa only [List.length_map] using hRun_len
  obtain ⟨dSort, _, io_sorted⟩ := computableInO_radixSortLSB_box io_bits io_keyed hEncIn
    leafSort_b_le hKey_len ⟨250, fun p r hr => leafSort_keyed_mem_bound p hr⟩
  have hSort_len : (fun p : BranchMeta × ℕ =>
      (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub) ((runBentleyBranch p.1 p.2).map fun q =>
        (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).length) ≼
      fun p => branchPotBound p.1 := ⟨1, fun p => by
    dsimp only
    rw [(perm_radixSortLSB _ _).length_eq, List.length_map, one_mul]
    exact (inner_traj_bounds p _ le_rfl).1.trans (Nat.le_succ _)⟩
  exact computableInO_streamMap_box io_sorted (ComputableInPolyTime.snd encBits encDomPoint)
    hSort_len ⟨250, fun p r hr =>
      leafSort_keyed_mem_bound p ((perm_radixSortLSB _ _).subset hr)⟩

private theorem countBranch_parts_le (dSort dCnt : ℕ) (p : BranchMeta × ℕ) :
    let L := (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub) ((runBentleyBranch p.1 p.2).map fun q =>
      (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd
    let D := max dSort dCnt
    let B := branchPotBound p.1 * (branchWidth p) ^ (2 * D + 2)
    linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
        (branchWidthSq p) dSort ≤ (2 ^ D + 1) * 4 * B ∧
      (L.length + 1) * (listMax (fun q => (encDomPoint q).length) L +
        Nat.size (L.length + 1) + 1) ^ dCnt ≤ 2 * 1000 ^ dCnt * B := by
  intro L D B
  have hperm : L.Perm (runBentleyBranch p.1 p.2) := by
    have h1 := (perm_radixSortLSB (1 + p.1.bAcc + p.1.par.bSub)
      ((runBentleyBranch p.1 p.2).map fun q =>
        (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd
    simpa only [L, List.map_map, Function.comp_def, List.map_id'] using h1
  have hlen : L.length ≤ branchPotBound p.1 := hperm.length_eq ▸ (inner_traj_bounds p _ le_rfl).1
  have hbw : 1 ≤ branchWidth p := by dsimp only [branchWidth]; omega
  have hpot1 : 1 ≤ branchPotBound p.1 := one_le_branchPotBound p.1
  have hW1 : (branchWidthSq p + 1) ^ dSort ≤ 2 ^ D * (branchWidth p) ^ (2 * D) :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans (branchWidthSq_pow_le p D)
  have hmax : listMax (fun q => (encDomPoint q).length) L ≤ 100 * (branchWidth p) ^ 2 :=
    listMax_le fun q hq => (inner_traj_bounds p _ le_rfl).2.2.1 q (hperm.subset hq)
  have hsz : Nat.size (L.length + 1) ≤ 10 * branchWidth p := by
    have hlt : L.length + 1 < 2 ^ (2 * p.1.part.scaleS + p.1.part.crossing.length + 6) := by
      have hlen_b := hlen.trans (branchPotBound_le_pow p.1)
      have hge2 : 2 ≤ 2 ^ (2 * p.1.part.scaleS + p.1.part.crossing.length + 5) :=
        Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega : 1 ≤ 2 * p.1.part.scaleS + p.1.part.crossing.length + 5)
      rw [pow_succ]; omega
    have hs1 : p.1.part.scaleS ≤ (encBranchMeta p.1).length := by
      have h := (encSparsePartition_scaleS_length_le p.1.part).trans
        (encBranchMeta_part_length_le p.1)
      simpa only [encUnary_apply, List.length_replicate] using h
    have hd1 : p.1.part.crossing.length ≤ (encBranchMeta p.1).length :=
      (length_le_length_encList encBottomGate _).trans
        ((encSparsePartition_crossing_length_le p.1.part).trans (encBranchMeta_part_length_le p.1))
    exact (Nat.size_le.mpr hlt).trans (by dsimp only [branchWidth]; omega)
  have hcntW : (listMax (fun q => (encDomPoint q).length) L + Nat.size (L.length + 1) + 1) ^ dCnt ≤
      1000 ^ dCnt * (branchWidth p) ^ (2 * D) := by
    have hsum : listMax (fun q => (encDomPoint q).length) L + Nat.size (L.length + 1) + 1 ≤
        1000 * (branchWidth p) ^ 2 := by nlinarith
    calc _ ≤ (1000 * (branchWidth p) ^ 2) ^ dCnt := Nat.pow_le_pow_left hsum _
      _ = 1000 ^ dCnt * (branchWidth p) ^ (2 * dCnt) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ 1000 ^ dCnt * (branchWidth p) ^ (2 * D) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbw (by omega))
  dsimp only [linearPolyBox, B]
  have hbw22 : (branchWidth p) ^ (2 * D) ≤ (branchWidth p) ^ (2 * D + 2) :=
    Nat.pow_le_pow_right hbw (by omega)
  have he1 : (encProd encBranchMeta encNat p).length ≤ 3 * branchWidth p := by
    dsimp only [branchWidth]; enc_len
  refine ⟨?_, ?_⟩
  · have he2 : (encProd encBranchMeta encNat p).length ≤ 3 * B := by
      have hbl : branchWidth p ≤ B := (Nat.le_self_pow (by omega) _).trans
        (Nat.le_mul_of_pos_left _ hpot1)
      exact he1.trans (Nat.mul_le_mul_left 3 hbl)
    have hprod : (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ dSort ≤ 2 * 2 ^ D * B :=
      ((Nat.mul_le_mul (by omega : branchPotBound p.1 + 1 ≤ 2 * branchPotBound p.1)
        (hW1.trans (Nat.mul_le_mul_left _ hbw22))).trans_eq (by dsimp only [B]; ring))
    calc (encProd encBranchMeta encNat p).length +
          (branchPotBound p.1 + 1) * (branchWidthSq p + 1) ^ dSort
        ≤ 3 * B + 2 * 2 ^ D * B := Nat.add_le_add he2 hprod
      _ = (3 + 2 * 2 ^ D) * B := by ring
      _ ≤ (2 ^ D + 1) * 4 * B := Nat.mul_le_mul_right B (by omega)
  · exact ((Nat.mul_le_mul (by omega : L.length + 1 ≤ 2 * branchPotBound p.1)
      (hcntW.trans (Nat.mul_le_mul_left _ hbw22))).trans_eq (by ring))

/-- Native `ComputableInO` time and space bound for a single `countBranch` call. -/
theorem computableInO_countBranch :
    ∃ d, ComputableInO (fun p : BranchMeta × ℕ => countBranch p.1 p.2)
      (encProd encBranchMeta encNat) encNat
      (fun p => branchPotBound p.1 * (branchWidth p) ^ d)
      (fun p => branchPotBound p.1 * (branchWidth p) ^ d) := by
  open ComputableInO in
  obtain ⟨dSort, io_leafList⟩ := computableInO_leafSort
  obtain ⟨dCnt, io_cntLeaf⟩ := computableInO_countLeafSorted
  let io_comp := io_cntLeaf.comp io_leafList
  let D := max dSort dCnt
  refine ⟨2 * D + 2, (io_comp.of_enc_eq fun _ => rfl).weaken ?_ ?_⟩
  all_goals
    refine ⟨(2 ^ D + 1) * (1000 ^ dCnt + 10) * 10, fun p => ?_⟩
    obtain ⟨hA, hB⟩ := countBranch_parts_le dSort dCnt p
    dsimp only at hA hB ⊢
    let L := (radixSortLSB (1 + p.1.bAcc + p.1.par.bSub) ((runBentleyBranch p.1 p.2).map fun q =>
      (leafSortKey p.1.accBound p.1.bAcc p.1.par.bSub q, q))).map Prod.snd
    let B := branchPotBound p.1 * (branchWidth p) ^ (2 * D + 2)
    have hsum : linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
          (branchWidthSq p) dSort +
        (L.length + 1) * (listMax (fun q => (encDomPoint q).length) L +
          Nat.size (L.length + 1) + 1) ^ dCnt ≤
        (2 ^ D + 1) * 4 * B + 2 * 1000 ^ dCnt * B := Nat.add_le_add hA hB
    calc linearPolyBox (encProd encBranchMeta encNat p).length (branchPotBound p.1)
            (branchWidthSq p) dSort +
          (L.length + 1) * (listMax (fun q => (encDomPoint q).length) L +
            Nat.size (L.length + 1) + 1) ^ dCnt
        ≤ (2 ^ D + 1) * 4 * B + 2 * 1000 ^ dCnt * B := hsum
      _ = ((2 ^ D + 1) * 4 + 2 * 1000 ^ dCnt) * B := by ring
      _ ≤ (2 ^ D + 1) * (1000 ^ dCnt + 10) * 10 * B := by
          refine Nat.mul_le_mul_right B ?_
          have h1 : 1 ≤ 2 ^ D + 1 := Nat.succ_pos _
          calc (2 ^ D + 1) * 4 + 2 * 1000 ^ dCnt
              ≤ (2 ^ D + 1) * 4 + (2 ^ D + 1) * (2 * 1000 ^ dCnt) :=
                Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h1) _
            _ ≤ (2 ^ D + 1) * (1000 ^ dCnt + 10) * 10 := by
                rw [← Nat.mul_add, mul_assoc]; refine Nat.mul_le_mul_left _ ?_; omega
      _ ≤ (2 ^ D + 1) * (1000 ^ dCnt + 10) * 10 * (B + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ B)

private theorem computableInPolyTime_safePartition (c : ℕ) :
    ComputableInPolyTime (safePartition c) (encIntThresholdCircuit 1) encSparsePartition := by
  open ComputableInPolyTime in
  have hcond := bool_and' (computableInPolyTime_sparseDepthTwoGuardBool c)
    (unary_beq (unary_sub' (const (sparseThresholdN0 c))
      ((Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
        encIntThresholdOp 1).fst')) (const 0))
  have hcond' : ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
      sparseDepthTwoGuardBool c x && decide (sparseThresholdN0 c ≤ x.1))
      (encIntThresholdCircuit 1) encBool :=
    hcond.of_enc_eq fun x => by
      congr 1; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.sub_eq_zero_iff_le]
  exact ComputableInPolyTime.ite hcond'
    ((computableInPolyTime_computePartition c).comp computableInPolyTime_extractSparseForm)
    (const default)

private def outerStep (q : BranchMeta × ℕ × ℕ) : BranchMeta × ℕ × ℕ :=
  (q.1, q.2.1 + 1, q.2.2 + countBranch q.1 q.2.1)

private theorem outerStep_parts_le (dBr dAdd dInc : ℕ) (q : BranchMeta × ℕ × ℕ) :
    let encSt := encProd encBranchMeta (encProd encNat encNat)
    let D := max (max dBr dAdd) dInc + 2
    let B := branchPotBound q.1 * ((encSt q).length + 1) ^ D
    ((encProd encNat encNat (q.2.2, countBranch q.1 q.2.1)).length + 1) ^ dAdd ≤ 10 ^ D * B ∧
      ((encNat q.2.1).length + 1) ^ dInc ≤ B ∧
      branchPotBound q.1 * (branchWidth (q.1, q.2.1)) ^ dBr ≤ B ∧
      (encSt q).length ≤ B := by
  intro encSt D B
  have hbw_le : branchWidth (q.1, q.2.1) ≤ (encSt q).length + 1 := by
    dsimp only [branchWidth, encSt]; enc_len
  have hpot1 := one_le_branchPotBound q.1
  have hcnt_len : (encNat (countBranch q.1 q.2.1)).length ≤ 3 * ((encSt q).length + 1) := by
    by_cases hm : validBranchMeta q.1 = true
    · have hle := countBranch_le_pow q.1 hm q.2.1
      have hs : q.1.part.scaleS ≤ (encBranchMeta q.1).length := by
        have h := (encSparsePartition_scaleS_length_le q.1.part).trans
          (encBranchMeta_part_length_le q.1)
        simpa only [encUnary_apply, List.length_replicate] using h
      have hsz : (countBranch q.1 q.2.1).size ≤ 2 * q.1.part.scaleS + 1 :=
        Nat.size_le.mpr (hle.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
      rw [length_encNat_eq_size]
      have : (encBranchMeta q.1).length ≤ (encSt q).length := by dsimp only [encSt]; enc_len
      omega
    · have hpts0 : runBentleyBranch q.1 q.2.1 = [] := by simp [runBentleyBranch, hm]
      have hnil : (radixSortLSB (1 + q.1.bAcc + q.1.par.bSub)
          ((runBentleyBranch q.1 q.2.1).map fun p =>
            (leafSortKey q.1.accBound q.1.bAcc q.1.par.bSub p, p))).map Prod.snd = [] := by
        have hp := (perm_radixSortLSB (1 + q.1.bAcc + q.1.par.bSub)
          ((runBentleyBranch q.1 q.2.1).map fun p =>
            (leafSortKey q.1.accBound q.1.bAcc q.1.par.bSub p, p))).map Prod.snd
        rw [hpts0, List.map_nil] at hp
        rw [hpts0, List.map_nil]
        exact hp.eq_nil
      have hnilCnt : countLeafSorted [] = 0 := by
        simpa only [List.range_zero, List.flatMap_nil, domPairCount, List.map_nil, List.sum_nil]
          using countLeafSorted_flatMap_range_eq_domPairCount [] (fun _ _ => true) 0
            (fun _ => []) (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun _ h => absurd h (Nat.not_lt_zero _))
      have h0 : countBranch q.1 q.2.1 = 0 := by
        dsimp only [countBranch]; rw [hnil, hnilCnt]
      rw [h0]; have : (encNat 0).length ≤ 2 := by decide
      omega
  have hpair_add : (encProd encNat encNat (q.2.2, countBranch q.1 q.2.1)).length + 1 ≤
      10 * ((encSt q).length + 1) := by
    have hacc : (encNat q.2.2).length ≤ (encSt q).length := by dsimp only [encSt]; enc_len
    simp only [length_encProd]; omega
  have h1 : ((encProd encNat encNat (q.2.2, countBranch q.1 q.2.1)).length + 1) ^ dAdd ≤
      10 ^ D * ((encSt q).length + 1) ^ D :=
    (Nat.pow_le_pow_left hpair_add _).trans ((Nat.mul_pow _ _ _).le.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
  have h2 : (encNat q.2.1).length + 1 ≤ (encSt q).length + 1 := by dsimp only [encSt]; enc_len
  have h3 : ((encNat q.2.1).length + 1) ^ dInc ≤ ((encSt q).length + 1) ^ D :=
    (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h4 : branchPotBound q.1 * (branchWidth (q.1, q.2.1)) ^ dBr ≤ B :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbw_le _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  have h5 : (encSt q).length ≤ B :=
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hpot1))
  exact ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hpot1)),
    h3.trans (Nat.le_mul_of_pos_left _ hpot1), h4, h5⟩

private theorem computableInO_outerStep :
    ∃ dS, ComputableInO outerStep (encProd encBranchMeta (encProd encNat encNat))
      (encProd encBranchMeta (encProd encNat encNat))
      (fun q => branchPotBound q.1 *
        ((encProd encBranchMeta (encProd encNat encNat) q).length + 1) ^ dS)
      (fun q => branchPotBound q.1 *
        ((encProd encBranchMeta (encProd encNat encNat) q).length + 1) ^ dS) := by
  open ComputableInO in
  obtain ⟨dBr, io_branch⟩ := computableInO_countBranch
  obtain ⟨dAdd, io_add⟩ := (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)).exists_computableInO_pow
  obtain ⟨dInc, io_inc⟩ :=
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.id' (encIn := encNat))
      (ComputableInPolyTime.const 1)).exists_computableInO_pow
  let hbr := io_branch.comp ((fst encBranchMeta (encProd encNat encNat)).prod
    (fst encNat encNat |>.comp (snd encBranchMeta (encProd encNat encNat))))
  let hsum := io_add.comp
    ((snd encNat encNat |>.comp (snd encBranchMeta (encProd encNat encNat))).prod hbr)
  let hall := (fst encBranchMeta (encProd encNat encNat)).prod
    ((io_inc.comp
      (fst encNat encNat |>.comp (snd encBranchMeta (encProd encNat encNat)))).prod hsum)
  let D := max (max dBr dAdd) dInc + 2
  refine ⟨D, hall.weaken ⟨10 ^ D + 10, fun q => ?_⟩ ⟨10 ^ D + 10, fun q => ?_⟩⟩
  all_goals
    obtain ⟨h1, h3, h4, h5⟩ := outerStep_parts_le dBr dAdd dInc q
    dsimp only at h1 h3 h4 h5 ⊢
    let B := branchPotBound q.1 * ((encProd encBranchMeta (encProd encNat encNat) q).length + 1) ^ D
    have h2 : (encProd encNat encNat q.2).length ≤ B :=
      (by enc_len : (encProd encNat encNat q.2).length ≤
        (encProd encBranchMeta (encProd encNat encNat) q).length).trans h5
    refine ((Nat.add_le_add h5 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h5 h2) h3)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h5 h2)
        (Nat.add_le_add (Nat.add_le_add h5 (Nat.add_le_add h5 h2)) h4)) h1))).trans_eq
      (by dsimp only [B, D]; ring)).trans (Nat.mul_le_mul_left _ (Nat.le_succ B))

private theorem outerStep_iter_inv (m : BranchMeta) (hm : validBranchMeta m = true) (t : ℕ) :
    (outerStep^[t] (m, 0, 0)).1 = m ∧
    (outerStep^[t] (m, 0, 0)).2.1 = t ∧
    (outerStep^[t] (m, 0, 0)).2.2 ≤ t * 2 ^ (2 * m.part.scaleS) := by
  induction t with
  | zero => exact ⟨rfl, rfl, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hbr := countBranch_le_pow m hm (outerStep^[t] (m, 0, 0)).2.1
    refine ⟨ih.1, by dsimp only [outerStep]; rw [ih.2.1], ?_⟩
    dsimp only [outerStep]; rw [ih.1]
    calc _ ≤ t * 2 ^ (2 * m.part.scaleS) + 2 ^ (2 * m.part.scaleS) :=
          Nat.add_le_add ih.2.2 hbr
      _ = (t + 1) * 2 ^ (2 * m.part.scaleS) := by ring

private theorem outer_traj_bounds (c : ℕ) {em C_m : ℕ}
    (hCm : ∀ x, (encBranchMeta (safeBranchMeta c x)).length ≤
      C_m * ((encIntThresholdCircuit 1 x).length + 1) ^ em)
    (x : Σ n, Circuit IntThreshold.signature n 1) (k : ℕ)
    (hk : k ≤ 2 ^ (safePartition c x).freeVars.length) :
    let encSt := encProd encBranchMeta (encProd encNat encNat)
    (outerStep^[k] (safeBranchMeta c x, 0, 0)).1 = safeBranchMeta c x ∧
    (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.1 = k ∧
    (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2 ≤ k * 2 ^ (2 * (safePartition c x).scaleS) ∧
    (encSt (outerStep^[k] (safeBranchMeta c x, 0, 0))).length ≤
      (10 * C_m + 30) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) := by
  intro encSt
  have ⟨hv, _, hfree_le⟩ := safeBranchMeta_valid c x
  obtain ⟨h1, h2, h3⟩ := outerStep_iter_inv (safeBranchMeta c x) hv k
  have hx_le : x.1 ≤ (encIntThresholdCircuit 1 x).length :=
    Circuit.le_length_encCircuit (σ := IntThreshold.signature) (m := 1) encIntThresholdOp x
  have hfree_x : (safePartition c x).freeVars.length ≤ x.1 :=
    (Nat.le_add_right _ _).trans hfree_le
  have hidx_len : (encNat k).length ≤ (encIntThresholdCircuit 1 x).length + 1 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le.mpr (hk.trans_lt (Nat.pow_lt_pow_right (by decide)
      (Nat.lt_succ_of_le hfree_x)))).trans (Nat.add_le_add_right hx_le 1)
  have hacc_le : (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2 ≤ 2 ^ x.1 := calc
    _ ≤ 2 ^ (safePartition c x).freeVars.length * 2 ^ (2 * (safePartition c x).scaleS) :=
        h3.trans (Nat.mul_le_mul_right _ hk)
    _ = 2 ^ ((safePartition c x).freeVars.length + 2 * (safePartition c x).scaleS) :=
        (pow_add _ _ _).symm
    _ ≤ 2 ^ x.1 := Nat.pow_le_pow_right (by decide) hfree_le
  have hacc_len : (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length ≤
      (encIntThresholdCircuit 1 x).length + 1 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le.mpr (hacc_le.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self x.1)))).trans
      (Nat.add_le_add_right hx_le 1)
  have hL1 : (encIntThresholdCircuit 1 x).length + 1 ≤
      ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero em) _
  have hm_len : (encBranchMeta (safeBranchMeta c x)).length ≤
      C_m * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
    (hCm x).trans (Nat.mul_le_mul_left C_m (Nat.pow_le_pow_right
      (Nat.succ_pos ((encIntThresholdCircuit 1 x).length)) (Nat.le_succ em)))
  have henc_st : (encSt (outerStep^[k] (safeBranchMeta c x, 0, 0))).length ≤
      (10 * C_m + 30) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) := by
    dsimp only [encSt]
    simp only [length_encProd]
    rw [h1, h2]
    let B1 := ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1)
    have hidx' : (encNat k).length ≤ B1 := hidx_len.trans hL1
    have hacc' : (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length ≤ B1 :=
      hacc_len.trans hL1
    have h1B : 1 ≤ B1 :=
      Nat.one_le_pow (em + 1) _ (Nat.succ_pos ((encIntThresholdCircuit 1 x).length))
    have h2m : 2 * (encBranchMeta (safeBranchMeta c x)).length ≤ 2 * C_m * B1 :=
      (Nat.mul_le_mul_left 2 hm_len).trans_eq (by ring)
    have h2i : 2 * (encNat k).length +
        (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length + 2 ≤ 5 * B1 :=
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hidx') hacc')
        (Nat.le_mul_of_pos_right 2 h1B)).trans_eq (by ring)
    have hcoeff : 2 * C_m + 5 ≤ 10 * C_m + 30 :=
      Nat.add_le_add (Nat.mul_le_mul_right C_m (by decide)) (by decide)
    calc 2 * (encBranchMeta (safeBranchMeta c x)).length + 1 +
          (2 * (encNat k).length + 1 +
            (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length)
        = 2 * (encBranchMeta (safeBranchMeta c x)).length +
            (2 * (encNat k).length +
              (encNat (outerStep^[k] (safeBranchMeta c x, 0, 0)).2.2).length + 2) := by ring
      _ ≤ 2 * C_m * B1 + 5 * B1 := Nat.add_le_add h2m h2i
      _ = (2 * C_m + 5) * B1 := by ring
      _ ≤ (10 * C_m + 30) * B1 := Nat.mul_le_mul_right B1 hcoeff
  exact ⟨h1, h2, h3, henc_st⟩

private theorem countSafePartition_parts_aux (dN dI dS em C_m L F S fnLen : ℕ)
    (hfn : fnLen + 1 ≤ 2 * (L + 1)) :
    let E := max (max dN dI) ((em + 1) * max dS 2) + 2
    let R := 2 ^ (S + S / 4 + 16) * ((10 * C_m + 31) * (L + 1) ^ (em + 1)) ^ dS
    let B := (10 * C_m + 30) * (L + 1) ^ (em + 1)
    let Target := 2 ^ (F + S + S / 4) * (L + 1) ^ E
    R ≤ (10 * C_m + 31) ^ dS * (2 ^ (S + S / 4 + 16) * (L + 1) ^ E) ∧
      (2 ^ F + 1) * 2 ^ (S + S / 4 + 16) ≤ 2 ^ 17 * 2 ^ (F + S + S / 4) ∧
      (L + 1) ^ dN ≤ (L + 1) ^ E ∧ (L + 1) ^ dI ≤ (L + 1) ^ E ∧
      B ≤ (10 * C_m + 30) * (L + 1) ^ E ∧
      (fnLen + 1) ^ 2 ≤ 4 * (L + 1) ^ E ∧
      1 ≤ Target ∧ L ≤ Target := by
  intro E R B Target
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hpowE : ((L + 1) ^ (em + 1)) ^ max dS 2 ≤ (L + 1) ^ E := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hL1 ((le_max_right (max dN dI) _).trans (Nat.le_add_right _ 2))
  have hR_le : R ≤ (10 * C_m + 31) ^ dS * (2 ^ (S + S / 4 + 16) * (L + 1) ^ E) := by
    dsimp only [R]
    have h1 : ((10 * C_m + 31) * (L + 1) ^ (em + 1)) ^ dS ≤
        (10 * C_m + 31) ^ dS * (L + 1) ^ E := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left ((10 * C_m + 31) ^ dS)
        ((Nat.pow_le_pow_right (Nat.one_le_pow (em + 1) (L + 1) hL1)
          (le_max_left dS 2)).trans hpowE)
    exact (Nat.mul_le_mul_left (2 ^ (S + S / 4 + 16)) h1).trans_eq (by ring)
  have hmul : (2 ^ F + 1) * 2 ^ (S + S / 4 + 16) ≤ 2 ^ 17 * 2 ^ (F + S + S / 4) := by
    have h2E : 2 ^ F + 1 ≤ 2 * 2 ^ F :=
      (Nat.add_le_add_left (Nat.one_le_two_pow (n := F)) (2 ^ F)).trans_eq (by ring)
    calc (2 ^ F + 1) * 2 ^ (S + S / 4 + 16)
        ≤ 2 * 2 ^ F * 2 ^ (S + S / 4 + 16) := Nat.mul_le_mul_right _ h2E
      _ = 2 ^ 1 * 2 ^ F * 2 ^ (S + S / 4 + 16) := by rw [pow_one]
      _ = 2 ^ (1 + F + (S + S / 4 + 16)) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (17 + (F + S + S / 4)) := by congr 1; omega
      _ = 2 ^ 17 * 2 ^ (F + S + S / 4) := pow_add 2 17 _
  have hdN_E : dN ≤ E := (le_max_left dN dI).trans ((le_max_left _ _).trans (Nat.le_add_right _ 2))
  have hdI_E : dI ≤ E := (le_max_right dN dI).trans ((le_max_left _ _).trans (Nat.le_add_right _ 2))
  have hm_E : max dS 2 ≤ E :=
    (Nat.le_mul_of_pos_left (max dS 2) (Nat.succ_pos em)).trans
      ((le_max_right (max dN dI) _).trans (Nat.le_add_right _ 2))
  have hsz2 : (fnLen + 1) ^ 2 ≤ 4 * (L + 1) ^ E := by
    have hsq := (Nat.pow_le_pow_left hfn 2).trans_eq (Nat.mul_pow 2 (L + 1) 2)
    rw [show (2 : ℕ) ^ 2 = 4 by decide] at hsq
    exact hsq.trans (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right hL1 ((le_max_right dS 2).trans hm_E)))
  have h1_pow : 1 ≤ 2 ^ (F + S + S / 4) := Nat.one_le_two_pow
  have h1_powE : 1 ≤ (L + 1) ^ E := Nat.one_le_pow E (L + 1) hL1
  have h2_ne : max dS 2 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (le_max_right dS 2))
  have hE_ne : E ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (by decide : 0 < 2))
  exact ⟨hR_le, hmul, Nat.pow_le_pow_right hL1 hdN_E, Nat.pow_le_pow_right hL1 hdI_E,
    Nat.mul_le_mul_left (10 * C_m + 30) ((Nat.le_self_pow h2_ne ((L + 1) ^ (em + 1))).trans hpowE),
    hsz2, Nat.mul_pos h1_pow h1_powE,
    ((Nat.le_succ L).trans (Nat.le_self_pow hE_ne (L + 1))).trans
      (Nat.le_mul_of_pos_left ((L + 1) ^ E) h1_pow)⟩

private theorem countSafePartition_parts_le (c dN dI dS em C_m : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    let L := (encIntThresholdCircuit 1 x).length
    let E := max (max dN dI) ((em + 1) * max dS 2) + 2
    let P := safePartition c x
    let R := 2 ^ (P.scaleS + P.scaleS / 4 + 16) *
      ((10 * C_m + 31) * (L + 1) ^ (em + 1)) ^ dS
    let B := (10 * C_m + 30) * (L + 1) ^ (em + 1)
    let Target := 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) * (L + 1) ^ E
    R ≤ (10 * C_m + 31) ^ dS * (2 ^ (P.scaleS + P.scaleS / 4 + 16) * (L + 1) ^ E) ∧
      (2 ^ P.freeVars.length + 1) * 2 ^ (P.scaleS + P.scaleS / 4 + 16) ≤
        2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) ∧
      (L + 1) ^ dN ≤ (L + 1) ^ E ∧ (L + 1) ^ dI ≤ (L + 1) ^ E ∧
      B ≤ (10 * C_m + 30) * (L + 1) ^ E ∧
      ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2 ≤ 4 * (L + 1) ^ E ∧
      1 ≤ Target ∧ L ≤ Target := by
  have hx_le : x.1 ≤ (encIntThresholdCircuit 1 x).length :=
    Circuit.le_length_encCircuit (σ := IntThreshold.signature) (m := 1) encIntThresholdOp x
  have hfree_le : (safePartition c x).freeVars.length ≤ x.1 :=
    (Nat.le_add_right _ _).trans (safeBranchMeta_valid c x).2.2
  have hfn : (encNat (2 ^ (safePartition c x).freeVars.length)).length + 1 ≤
      2 * ((encIntThresholdCircuit 1 x).length + 1) := by
    rw [length_encNat_eq_size]
    have hsz1 : (2 ^ (safePartition c x).freeVars.length).size ≤ x.1 + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hfree_le))
    exact (Nat.add_le_add_right (hsz1.trans (Nat.add_le_add_right hx_le 1)) 1).trans
      ((Nat.add_le_add_left (Nat.succ_pos (encIntThresholdCircuit 1 x).length)
        ((encIntThresholdCircuit 1 x).length + 1)).trans_eq
        (Nat.two_mul ((encIntThresholdCircuit 1 x).length + 1)).symm)
  exact countSafePartition_parts_aux dN dI dS em C_m (encIntThresholdCircuit 1 x).length
    (safePartition c x).freeVars.length (safePartition c x).scaleS
    (encNat (2 ^ (safePartition c x).freeVars.length)).length hfn

private theorem countSafePartition_weaken_le (c dN dI dS em C_m : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    let L := (encIntThresholdCircuit 1 x).length
    let E := max (max dN dI) ((em + 1) * max dS 2) + 2
    let P := safePartition c x
    let R := 2 ^ (P.scaleS + P.scaleS / 4 + 16) *
      ((10 * C_m + 31) * (L + 1) ^ (em + 1)) ^ dS
    let B := (10 * C_m + 30) * (L + 1) ^ (em + 1)
    let Target := 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) * (L + 1) ^ E
    let K := 2 ^ 17 * ((10 * C_m + 31) ^ dS + 10 * C_m + 40)
    ((L + 1) ^ dN + (L + 1) ^ dI + (2 ^ P.freeVars.length + 1) *
      (R + B + ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2) ≤ K * (Target + 1)) ∧
    ((L + 1) ^ dN + (L + 1) ^ dI + R + B + (encNat (2 ^ P.freeVars.length)).length ≤
      K * (Target + 1)) := by
  intro L E P R B Target K
  obtain ⟨hR, hmul, hN, hI, hB, hsz, _, _⟩ := countSafePartition_parts_le c dN dI dS em C_m x
  have hpow2 : 1 ≤ 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) := Nat.one_le_two_pow
  have hN' : (L + 1) ^ dN ≤ Target := hN.trans (Nat.le_mul_of_pos_left _ hpow2)
  have hI' : (L + 1) ^ dI ≤ Target := hI.trans (Nat.le_mul_of_pos_left _ hpow2)
  have hpowS : 1 ≤ 2 ^ (P.scaleS + P.scaleS / 4 + 16) := Nat.one_le_two_pow
  have hFmul : (2 ^ P.freeVars.length + 1) ≤
      2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) :=
    (Nat.le_mul_of_pos_right _ hpowS).trans hmul
  have hTR : (2 ^ P.freeVars.length + 1) * R ≤ 2 ^ 17 * (10 * C_m + 31) ^ dS * Target := by
    calc _ ≤ (2 ^ P.freeVars.length + 1) *
            ((10 * C_m + 31) ^ dS * (2 ^ (P.scaleS + P.scaleS / 4 + 16) * (L + 1) ^ E)) :=
          Nat.mul_le_mul_left _ hR
      _ = (10 * C_m + 31) ^ dS *
            ((2 ^ P.freeVars.length + 1) * 2 ^ (P.scaleS + P.scaleS / 4 + 16) * (L + 1) ^ E) := by
          ring
      _ ≤ (10 * C_m + 31) ^ dS *
            (2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4) * (L + 1) ^ E) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
      _ = 2 ^ 17 * (10 * C_m + 31) ^ dS * Target := by dsimp only [Target]; ring
  have hTB : (2 ^ P.freeVars.length + 1) * B ≤ 2 ^ 17 * (10 * C_m + 30) * Target := by
    calc _ ≤ (2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4)) *
            ((10 * C_m + 30) * (L + 1) ^ E) := Nat.mul_le_mul hFmul hB
      _ = 2 ^ 17 * (10 * C_m + 30) * Target := by dsimp only [Target]; ring
  have hTsz : (2 ^ P.freeVars.length + 1) * ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2 ≤
      2 ^ 17 * 4 * Target := by
    calc _ ≤ (2 ^ 17 * 2 ^ (P.freeVars.length + P.scaleS + P.scaleS / 4)) * (4 * (L + 1) ^ E) :=
          Nat.mul_le_mul hFmul hsz
      _ = 2 ^ 17 * 4 * Target := by dsimp only [Target]; ring
  have hmain : (L + 1) ^ dN + (L + 1) ^ dI + (2 ^ P.freeVars.length + 1) *
      (R + B + ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2) ≤ K * (Target + 1) := by
    calc _ = (L + 1) ^ dN + (L + 1) ^ dI + ((2 ^ P.freeVars.length + 1) * R +
            (2 ^ P.freeVars.length + 1) * B +
            (2 ^ P.freeVars.length + 1) * ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2) := by
          ring
      _ ≤ Target + Target + (2 ^ 17 * (10 * C_m + 31) ^ dS * Target +
            2 ^ 17 * (10 * C_m + 30) * Target + 2 ^ 17 * 4 * Target) :=
          Nat.add_le_add (Nat.add_le_add hN' hI') (Nat.add_le_add (Nat.add_le_add hTR hTB) hTsz)
      _ = (2 + 2 ^ 17 * (10 * C_m + 31) ^ dS + 2 ^ 17 * (10 * C_m + 30) + 2 ^ 17 * 4) * Target := by
          ring
      _ ≤ K * Target := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
      _ ≤ K * (Target + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  refine ⟨hmain, le_trans ?_ hmain⟩
  have hlen_sq : (encNat (2 ^ P.freeVars.length)).length ≤
      ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have h1mul : R + B + (encNat (2 ^ P.freeVars.length)).length ≤
      (2 ^ P.freeVars.length + 1) * (R + B + ((encNat (2 ^ P.freeVars.length)).length + 1) ^ 2) :=
    (Nat.add_le_add_left hlen_sq _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  omega

private theorem outerStep_iter_eq (m : BranchMeta) (k : ℕ) :
    outerStep^[k] (m, 0, 0) = (m, k, ((List.range k).map (countBranch m)).sum) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    rfl

private theorem outerStep_eq_countPartitionSharpSAT (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) :
    countPartitionSharpSAT (safePartition c x) =
      (outerStep^[2 ^ (safePartition c x).freeVars.length] (safeBranchMeta c x, 0, 0)).2.2 := by
  rw [outerStep_iter_eq]; rfl

/-- Native multi-tape TM `ComputableInO` time and space bound for counting on `safePartition c x`.
-/
theorem computableInO_countSafePartition (c : ℕ) :
    ∃ e, ComputableInO (fun x => countPartitionSharpSAT (safePartition c x))
      (encIntThresholdCircuit 1) encNat
      (fun x => 2 ^ ((safePartition c x).freeVars.length + (safePartition c x).scaleS +
        (safePartition c x).scaleS / 4) * ((encIntThresholdCircuit 1 x).length + 1) ^ e)
      (fun x => 2 ^ ((safePartition c x).freeVars.length + (safePartition c x).scaleS +
        (safePartition c x).scaleS / 4) * ((encIntThresholdCircuit 1 x).length + 1) ^ e) := by
  open ComputableInO in
  have hmetaPT : ComputableInPolyTime (safeBranchMeta c)
      (encIntThresholdCircuit 1) encBranchMeta :=
    computableInPolyTime_mkBranchMeta.comp (computableInPolyTime_safePartition c)
  obtain ⟨C_m, em, hCm⟩ := hmetaPT.polyBounded_length.exists_le
  have hnPT : ComputableInPolyTime (fun x => 2 ^ (safePartition c x).freeVars.length)
      (encIntThresholdCircuit 1) encNat := by
    open ComputableInPolyTime in
    exact binary_two_pow.comp ((length_list encNat).comp
      (encSparsePartition_freeVars_polyTime (computableInPolyTime_safePartition c)))
  obtain ⟨dN, io_n⟩ := hnPT.exists_computableInO_pow
  have hinitPT : ComputableInPolyTime (fun x => (safeBranchMeta c x, 0, 0))
      (encIntThresholdCircuit 1) (encProd encBranchMeta (encProd encNat encNat)) := by
    open ComputableInPolyTime in
    exact hmetaPT.prod ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 0))
  obtain ⟨dI, io_init⟩ := hinitPT.exists_computableInO_pow
  obtain ⟨dS, io_step⟩ := computableInO_outerStep
  let R (x : Σ n, Circuit IntThreshold.signature n 1) :=
    2 ^ ((safePartition c x).scaleS + (safePartition c x).scaleS / 4 + 16) *
      ((10 * C_m + 31) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1)) ^ dS
  let B (x : Σ n, Circuit IntThreshold.signature n 1) :=
    (10 * C_m + 30) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1)
  have hit := ComputableInO.iterate io_n io_init io_step (R := R) (Q := R) (B := B)
    (fun x k hk => by
      obtain ⟨h1, _, _, hlen⟩ := outer_traj_bounds c hCm x k hk
      have hpot := branchPotBound_sparse_le (safeBranchMeta c x) (safeBranchMeta_valid c x).2.1
      have hP1 : 1 ≤ ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
        Nat.one_le_pow (em + 1) _ (Nat.succ_pos ((encIntThresholdCircuit 1 x).length))
      have hlen1 : (encProd encBranchMeta (encProd encNat encNat)
          (outerStep^[k] (safeBranchMeta c x, 0, 0))).length + 1 ≤
          (10 * C_m + 31) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
        (Nat.add_le_add_right hlen 1).trans ((Nat.add_le_add_left hP1 _).trans_eq (by ring))
      rw [h1]; exact Nat.mul_le_mul hpot (Nat.pow_le_pow_left hlen1 dS))
    (fun x k hk => by
      obtain ⟨h1, _, _, hlen⟩ := outer_traj_bounds c hCm x k hk
      have hpot := branchPotBound_sparse_le (safeBranchMeta c x) (safeBranchMeta_valid c x).2.1
      have hP1 : 1 ≤ ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
        Nat.one_le_pow (em + 1) _ (Nat.succ_pos ((encIntThresholdCircuit 1 x).length))
      have hlen1 : (encProd encBranchMeta (encProd encNat encNat)
          (outerStep^[k] (safeBranchMeta c x, 0, 0))).length + 1 ≤
          (10 * C_m + 31) * ((encIntThresholdCircuit 1 x).length + 1) ^ (em + 1) :=
        (Nat.add_le_add_right hlen 1).trans ((Nat.add_le_add_left hP1 _).trans_eq (by ring))
      rw [h1]; exact Nat.mul_le_mul hpot (Nat.pow_le_pow_left hlen1 dS))
    (fun x k hk => (outer_traj_bounds c hCm x k hk).2.2.2)
  let E := max (max dN dI) ((em + 1) * max dS 2) + 2
  refine ⟨E, (snd' (snd' hit)).of_enc_eq
    (fun x => congrArg encNat (outerStep_eq_countPartitionSharpSAT c x)) |>.weaken
    ⟨2 ^ 17 * ((10 * C_m + 31) ^ dS + 10 * C_m + 40),
      fun x => (countSafePartition_weaken_le c dN dI dS em C_m x).1⟩
    ⟨2 ^ 17 * ((10 * C_m + 31) ^ dS + 10 * C_m + 40),
      fun x => (countSafePartition_weaken_le c dN dI dS em C_m x).2⟩⟩

end Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo

