/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat-Point Bentley Multidimensional Dominance Engine

Reusable offline Bentley multidimensional red-blue dominance counting engine on flat worklists
(`List DomPoint`), compiled to native `Turing.MultiTapeTM.ComputableInO` streaming radix-sort and
median-split passes (following [ImpagliazzoPaturiSchneider2013], FOCS 2013).

## Main definitions

* `Cslib.Algorithms.BentleyDominance.DomPoint`, `encDomPoint`, `DomPassParams`,
  `encDomPassParams`: flat-worklist red/blue point and pass-parameter records with `MultiTapeTM`
  encodings.
* `Cslib.Algorithms.BentleyDominance.bentleyPass`: one complete radix-sort + run-length +
  median-split dominance pass on a flat worklist.
* `Cslib.Algorithms.BentleyDominance.domScore`, `domPairMatch`, `domPairCount`,
  `countLeafSorted`: exact dominance pair count and 1D leaf tally.
* `Cslib.Algorithms.BentleyDominance.BentleyInv`, `potFactor`, `groupPot`, `totalPot`:
  structural invariant and binomial work potential `2 * C(k + d + 1, d + 1) - 1`.

## Main results

* `Cslib.Algorithms.BentleyDominance.bentleyPass_iterate_spec`: multi-round exactness of
  `domPairCount`, preservation of `BentleyInv`, and monotonicity of `totalPot`.
* `Cslib.Algorithms.BentleyDominance.countLeafSorted_flatMap_range_eq_domPairCount`: leaf-tally
  exactness on grouped leaf streams.
* `Cslib.Algorithms.BentleyDominance.computableInO_bentleyPass`,
  `computableInO_countLeafSorted`: native `MultiTapeTM` `ComputableInO` bounds for one dominance
  pass and the final leaf tally.
-/

public section

namespace Cslib.Algorithms.BentleyDominance

open Finset Cslib.BitString Turing.MultiTapeTM

/-! ### Flat-Point Bentley Multidimensional Dominance Engine -/

/-- A point in the flat-list Bentley multidimensional dominance worklist: belongs to subproblem
`subId`, has color `isRed` (`true` = left-half red point, `false` = right-half blue point),
carries remaining dominance coordinates `coords` (in reverse order, head = active split coordinate),
and accumulated scalar score `acc`. -/
structure DomPoint where
  /-- Binary subproblem identifier (`0` initially, mapped to `4 * subId + c` per split). -/
  subId : ℕ
  /-- `true` for left-half red points, `false` for right-half blue points. -/
  isRed : Bool
  /-- Remaining dominance coordinates (head = active split coordinate, empty at leaf). -/
  coords : List ℤ
  /-- Accumulated scalar score (red) or threshold (blue). -/
  acc : ℤ
  deriving DecidableEq

instance : Inhabited DomPoint := ⟨⟨0, false, [], 0⟩⟩

/-- Multi-tape encoding of `DomPoint`. -/
enc_structure encDomPoint : DomPoint where
  subId : encNat,
  isRed : encBool,
  coords : (encList encIntBin),
  acc : encIntBin

/-- Static pass parameters shared across all points during one Bentley dominance split pass. -/
structure DomPassParams where
  /-- Coordinate weights in forward order (`topWeights.getD rest.length 0` is the weight of the
  active head coordinate when `coords = _ :: rest`). -/
  topWeights : List ℤ
  /-- Bit width for `subId` keys in `radixSortLSB`. -/
  bSub : ℕ
  /-- Bit width for shifted coordinate keys in `radixSortLSB`. -/
  bCoord : ℕ
  /-- Positive offset shifting every coordinate into `[0, 2 ^ bCoord)`. -/
  coordShift : ℤ
  deriving DecidableEq

instance : Inhabited DomPassParams := ⟨⟨[], 0, 0, 0⟩⟩

/-- Multi-tape encoding of `DomPassParams` (unary bit-widths `bSub`, `bCoord` so
`BitString.lowBits` keys have polynomial output size). -/
enc_structure encDomPassParams : DomPassParams where
  topWeights : (encList encIntBin),
  bSub : encUnary,
  bCoord : encUnary,
  coordShift : encIntBin

/-- Build the LSB-first sort key `[isRed] ++ BitString.lowBits bCoord (head + shift) ++
BitString.lowBits bSub subId`
so `radixSortLSB (1 + bCoord + bSub)` sorts lexicographically by `(subId, headCoord, isRed)` with
**blue (`false`) strictly before red (`true`) on coordinate ties**. -/
private def domSortKey (par : DomPassParams) (p : DomPoint) : List Bool :=
  p.isRed :: (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat ++
    BitString.lowBits par.bSub p.subId)

/-- Run-length counting state `(hasCur, curId, curCnt)` for `runLengthsPass`. -/
private structure RunLenState where
  /-- Whether an active run is currently open. -/
  hasCur : Bool
  /-- Subproblem identifier `subId` of the active run. -/
  curId : ℕ
  /-- Number of points seen so far in the active run. -/
  curCnt : ℕ
  deriving DecidableEq

private instance : Inhabited RunLenState := ⟨⟨false, 0, 0⟩⟩

/-- Multi-tape encoding of `RunLenState` (`encBool`, `encNat`, `encNat`). -/
private enc_structure encRunLenState : RunLenState where
  hasCur : encBool,
  curId : encNat,
  curCnt : encNat

/-- Next state of streaming run-length counting on `Option DomPoint` (ending with `none`). -/
private def runLenNext (st : RunLenState) : Option DomPoint → RunLenState
  | some p =>
      if st.hasCur && p.subId == st.curId then ⟨true, st.curId, st.curCnt + 1⟩
      else ⟨true, p.subId, 1⟩
  | none => ⟨false, 0, 0⟩

/-- Emitted `(subId, len)` run-length header on transition. -/
private def runLenEmit (st : RunLenState) : Option DomPoint → List (ℕ × ℕ)
  | some p =>
      if st.hasCur && p.subId == st.curId then []
      else if st.hasCur then [(st.curId, st.curCnt)]
      else []
  | none => if st.hasCur then [(st.curId, st.curCnt)] else []

/-- Recursive streaming helper for `computeRunLengths`. -/
private def computeRunLengths.go (st : RunLenState) : List (Option DomPoint) → List (ℕ × ℕ)
  | [] => []
  | x :: xs => runLenEmit st x ++ computeRunLengths.go (runLenNext st x) xs

/-- Streaming run-length computation over `pts` (already grouped by `subId`). -/
private def computeRunLengths (pts : List DomPoint) : List (ℕ × ℕ) :=
  computeRunLengths.go ⟨false, 0, 0⟩ (pts.map some ++ [none])

/-- Median-split state `(curLen, pos)` for emitting the 4 Bentley quadrants. -/
private structure SplitState where
  /-- Total size `|G|` of the current `subId` group. -/
  curLen : ℕ
  /-- Zero-based index of the next point within the current `subId` group. -/
  pos : ℕ
  deriving DecidableEq

private instance : Inhabited SplitState := ⟨⟨0, 0⟩⟩

/-- Multi-tape encoding of `SplitState` (`encNat`, `encNat`). -/
private enc_structure encSplitState : SplitState where
  curLen : encNat,
  pos : encNat

/-- Next state during the median-split pass over header-merged `Sum ℕ DomPoint` stream. -/
private def splitNext (st : SplitState) : Sum ℕ DomPoint → SplitState
  | .inl len => ⟨len, 0⟩
  | .inr _ => ⟨st.curLen, st.pos + 1⟩

/-- Emit child `DomPoint`s for one item of the header-merged `Sum ℕ DomPoint` stream:
* Leaf (`coords = []`): preserve with `subId := 4 * subId`.
* Singleton (`curLen ≤ 1`): drop (zero red-blue pairs).
* Internal (`coords = _ :: rest`, `curLen ≥ 2`, `mid = curLen / 2`):
  - `pos < mid` (left half `L`): emit into Child `0` (`L`), plus Child `2` (`R_red × L_blue`) if
    blue or Child `3` (`L_red × R_blue`) if red.
  - `pos ≥ mid` (right half `R`): emit into Child `1` (`R`), plus Child `2` (`R_red × L_blue`,
    adding `topWeights.getD rest.length 0` to `acc`) if red or Child `3` (`L_red × R_blue`) if
    blue. -/
private def splitEmit (topW : List ℤ) (st : SplitState) : Sum ℕ DomPoint → List DomPoint
  | .inl _ => []
  | .inr p =>
      match p.coords with
      | [] => [⟨4 * p.subId, p.isRed, [], p.acc⟩]
      | _ :: rest =>
          if st.curLen ≤ 1 then []
          else
            let mid := st.curLen / 2
            let wj := topW.getD rest.length 0
            if st.pos < mid then
              if p.isRed then
                [⟨4 * p.subId, true, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 3, true, rest, p.acc⟩]
              else
                [⟨4 * p.subId, false, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 2, false, rest, p.acc⟩]
            else
              if p.isRed then
                [⟨4 * p.subId + 1, true, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 2, true, rest, p.acc + wj⟩]
              else
                [⟨4 * p.subId + 1, false, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 3, false, rest, p.acc⟩]

/-- Recursive streaming helper for `runSplitStream`. -/
private def runSplitStream.go (topW : List ℤ) (st : SplitState) :
    List (Sum ℕ DomPoint) → List DomPoint
  | [] => []
  | x :: xs => splitEmit topW st x ++ runSplitStream.go topW (splitNext st x) xs

/-- Streaming median-split over a header-merged `List (Sum ℕ DomPoint)`. -/
private def runSplitStream (topW : List ℤ) (items : List (Sum ℕ DomPoint)) : List DomPoint :=
  runSplitStream.go topW ⟨0, 0⟩ items

/-- **One complete Bentley multidimensional dominance pass**:
1. Sort `pts` by `(subId, headCoord, isRed)` via `radixSortLSB (1 + bCoord + bSub)` (blue before red
   on coordinate ties).
2. Compute contiguous run lengths `(subId, len)` via `computeRunLengths`.
3. Stable-merge headers (`false :: BitString.lowBits bSub id`) immediately before each `subId` run
   (`true :: BitString.lowBits bSub p.subId`) via `radixSortLSB (1 + bSub)`.
4. Stream-emit the 4 median-split children via `runSplitStream`. -/
def bentleyPass (par : DomPassParams) (pts : List DomPoint) : List DomPoint :=
  let keyed := pts.map fun p => (domSortKey par p, p)
  let sorted := (radixSortLSB (1 + par.bCoord + par.bSub) keyed).map Prod.snd
  let rls := computeRunLengths sorted
  let hdrItems : List (List Bool × Sum ℕ DomPoint) :=
    rls.map fun q => (false :: BitString.lowBits par.bSub q.1, Sum.inl q.2)
  let ptItems : List (List Bool × Sum ℕ DomPoint) :=
    sorted.map fun p => (true :: BitString.lowBits par.bSub p.subId, Sum.inr p)
  let merged := (radixSortLSB (1 + par.bSub) (hdrItems ++ ptItems)).map Prod.snd
  runSplitStream par.topWeights merged

/-- Leaf tally state `(hasCur, curId, seenRed, total)` for 1D dominance counting within each
`subId` group. -/
private structure LeafTallyState where
  /-- Whether at least one point has been scanned. -/
  hasCur : Bool
  /-- Active leaf subproblem identifier `subId`. -/
  curId : ℕ
  /-- Count of red points already scanned in the current `subId` group. -/
  seenRed : ℕ
  /-- Cumulative count of dominated red-blue pairs across all groups scanned so far. -/
  total : ℕ
  deriving DecidableEq

private instance : Inhabited LeafTallyState := ⟨⟨false, 0, 0, 0⟩⟩

/-- Multi-tape encoding of `LeafTallyState` (`encBool`, `encNat`, `encNat`, `encNat`). -/
private enc_structure encLeafTallyState : LeafTallyState where
  hasCur : encBool,
  curId : encNat,
  seenRed : encNat,
  total : encNat

/-- Single-point tally step: resets `seenRed` on `subId` change, increments `seenRed` on red points,
and adds `seenRed` to `total` on blue points. -/
private def leafTallyStep (st : LeafTallyState) (p : DomPoint) : LeafTallyState :=
  let seen := if st.hasCur && p.subId == st.curId then st.seenRed else 0
  if p.isRed then ⟨true, p.subId, seen + 1, st.total⟩
  else ⟨true, p.subId, seen, st.total + seen⟩

/-- Count `(r, b)` pairs with `r` red, `b` blue, same `subId`, and `r` preceding `b` in `pts`. -/
def countLeafSorted (pts : List DomPoint) : ℕ :=
  (pts.foldl leafTallyStep ⟨false, 0, 0, 0⟩).total

/-! ### Functional Exactness & Potential Bound of `bentleyPass` -/

/-- Exact dominance score contributed by remaining coordinates `csR` (red) vs `csB` (blue) stored
in reverse order (`head` = index `rest.length`). -/
@[expose] def domScore (topW : List ℤ) : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: ra, b :: rb => (if b ≤ a then topW.getD ra.length 0 else 0) + domScore topW ra rb

/-- Whether red point `r` and blue point `b` belong to the same subproblem and satisfy leaf
predicate `P` after accounting for all remaining dominance coordinates. -/
@[expose] def domPairMatch (topW : List ℤ) (P : ℤ → ℤ → Bool) (r b : DomPoint) : Bool :=
  decide (r.subId = b.subId) && r.isRed && !b.isRed &&
    P (r.acc + domScore topW r.coords b.coords) b.acc

/-- Total number of matching `(r, b)` pairs in `pts`. -/
@[expose] def domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool) (pts : List DomPoint) : ℕ :=
  (pts.map fun r => (pts.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum

/-- `domPairCount` is invariant under list permutations. -/
lemma domPairCount_perm (topW : List ℤ) (P : ℤ → ℤ → Bool) {l₁ l₂ : List DomPoint}
    (h : l₁.Perm l₂) : domPairCount topW P l₁ = domPairCount topW P l₂ := by
  unfold domPairCount
  have hinner (r : DomPoint) :
      (l₁.map fun b => if domPairMatch topW P r b then 1 else 0).sum =
        (l₂.map fun b => if domPairMatch topW P r b then 1 else 0).sum :=
    (h.map _).sum_eq
  simp_rw [hinner]
  exact (h.map _).sum_eq

private lemma domPairCount_append_disjoint (topW : List ℤ) (P : ℤ → ℤ → Bool)
    {l₁ l₂ : List DomPoint} (hdisj : ∀ p ∈ l₁, ∀ q ∈ l₂, p.subId ≠ q.subId) :
    domPairCount topW P (l₁ ++ l₂) = domPairCount topW P l₁ + domPairCount topW P l₂ := by
  unfold domPairCount
  simp only [List.map_append, List.sum_append]
  have hz1 : (l₁.map fun r => (l₂.map fun b =>
    if domPairMatch topW P r b then 1 else 0).sum).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have hne := hdisj r hr b hb
    simp only [domPairMatch, decide_eq_false hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hz2 : (l₂.map fun r => (l₁.map fun b =>
    if domPairMatch topW P r b then 1 else 0).sum).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have hne := (hdisj b hb r hr).symm
    simp only [domPairMatch, decide_eq_false hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hadd (A B C : List DomPoint) :
      (A.map fun r =>
        (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum +
          (C.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum =
      (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum +
        (A.map fun r => (C.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum := by
    induction A with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih]; omega
  rw [hadd l₁ l₁ l₂, hadd l₂ l₁ l₂, hz1, hz2]; omega

private lemma domPairCount_flatMap_disjoint {α : Type*} (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (xs : List α) (f : α → List DomPoint)
    (hdisj : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
      ∀ p ∈ f xs[i], ∀ q ∈ f xs[j], p.subId ≠ q.subId) :
    domPairCount topW P (xs.flatMap f) = (xs.map fun a => domPairCount topW P (f a)).sum := by
  induction xs with
  | nil => simp [domPairCount]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, domPairCount_append_disjoint]
    · rw [ih fun i j hi hj hne => hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi)
        (Nat.succ_lt_succ hj) (by omega)]
    · intro p hp q hq
      obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.mp hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact hdisj 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (by omega) p hp q hqy

/-- Potential factor `F(k, d) = 2 * C(k + d + 1, d + 1) - 1`, satisfying
`1 + F(k - 1, d) + F(k, d - 1) = F(k, d)` by Pascal's identity. -/
@[expose] def potFactor (k d : ℕ) : ℕ :=
  2 * Nat.choose (k + d + 1) (d + 1) - 1

private lemma potFactor_pos (k d : ℕ) : 1 ≤ potFactor k d := by
  have h1 : 1 ≤ Nat.choose (k + d + 1) (d + 1) :=
    Nat.choose_pos (by omega)
  dsimp only [potFactor]; omega

private lemma potFactor_pascal (k d : ℕ) :
    1 + potFactor k (d + 1) + potFactor (k + 1) d = potFactor (k + 1) (d + 1) := by
  have h1 := potFactor_pos k (d + 1)
  have h2 := potFactor_pos (k + 1) d
  have hch : Nat.choose (k + (d + 1) + 1) (d + 1 + 1) + Nat.choose (k + 1 + d + 1) (d + 1) =
      Nat.choose (k + 1 + (d + 1) + 1) (d + 1 + 1) := by
    have heq1 : k + (d + 1) + 1 = k + d + 2 := by omega
    have heq2 : k + 1 + d + 1 = k + d + 2 := by omega
    have heq3 : k + 1 + (d + 1) + 1 = (k + d + 2) + 1 := by omega
    rw [heq1, heq2, heq3, Nat.choose_succ_succ (k + d + 2) (d + 1), add_comm]
  dsimp only [potFactor] at h1 h2 ⊢
  omega

/-- Ceiling log2 `k = Nat.clog 2 m` satisfies `m ≤ 2 ^ k` and halving decreases `clog 2` by `1`. -/
private lemma clog_half_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (m / 2) ≤ Nat.clog 2 m - 1 ∧ Nat.clog 2 (m - m / 2) ≤ Nat.clog 2 m - 1 := by
  have hk1 : 1 ≤ Nat.clog 2 m := by
    have : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
    omega
  have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  rw [hpow] at hle
  constructor
  · exact Nat.clog_le_iff_le_pow (by decide) |>.mpr (by omega)
  · exact Nat.clog_le_iff_le_pow (by decide) |>.mpr (by omega)

/-- Potential of a single uniform-dimension `subId` group `G`:
`G.length * potFactor (Nat.clog 2 G.length) d`. -/
@[expose] def groupPot (G : List DomPoint) : ℕ :=
  G.length * potFactor (Nat.clog 2 G.length) (G.headD default).coords.length

/-- Monotonicity of `m * potFactor k d` in the log-size budget `k`. -/
lemma groupPot_mono_k {m k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) :
    m * potFactor k₁ d ≤ m * potFactor k₂ d := by
  refine Nat.mul_le_mul_left m ?_
  have hch : Nat.choose (k₁ + d + 1) (d + 1) ≤ Nat.choose (k₂ + d + 1) (d + 1) :=
    Nat.choose_le_choose (d + 1) (by omega)
  dsimp only [potFactor]; omega

private lemma length_le_groupPot (G : List DomPoint) : G.length ≤ groupPot G := by
  unfold groupPot
  exact Nat.le_mul_of_pos_right _ (potFactor_pos _ _)

/-- Prefix sum of absolute integer weights advances by `|ws.getD d 0|`. -/
lemma sum_natAbs_take_succ (ws : List ℤ) (d : ℕ) :
    ((ws.take (d + 1)).map Int.natAbs).sum =
      ((ws.take d).map Int.natAbs).sum + (ws.getD d 0).natAbs := by
  by_cases hd : d < ws.length
  · rw [List.take_succ_eq_append_getElem hd, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hd, Option.getD_some]
  · have hge : ws.length ≤ d := by omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
      Int.natAbs_zero, add_zero]

private lemma sum_natAbs_take_le (ws : List ℤ) (d : ℕ) :
    ((ws.take d).map Int.natAbs).sum ≤ ((ws.take (d + 1)).map Int.natAbs).sum := by
  rw [sum_natAbs_take_succ]; omega

/-- Exact structural invariant maintained across all `R` iterations of `bentleyPass par`:
* `subId < 4 ^ t`;
* every `coords.length ≤ D₀` and every coordinate lies inside `[-coordShift, 2^bCoord -
  coordShift)`;
* every `acc` plus the sum of remaining `|topWeights|` stays within `A`;
* every `subId` group has uniform `coords.length`, and every non-leaf group satisfies
  `Nat.clog 2 G.length + d ≤ R - t`. -/
structure BentleyInv (par : DomPassParams) (R A D₀ t : ℕ) (pts : List DomPoint) : Prop where
  hsub : ∀ p ∈ pts, p.subId < 4 ^ t
  hlen : ∀ p ∈ pts, p.coords.length ≤ D₀
  hcoord : ∀ p ∈ pts, ∀ c ∈ p.coords,
    0 ≤ c + par.coordShift ∧ (c + par.coordShift).toNat < 2 ^ par.bCoord
  hacc : ∀ p ∈ pts,
    p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A
  hunif : ∀ p ∈ pts, ∀ q ∈ pts, p.subId = q.subId → p.coords.length = q.coords.length
  hbud : ∀ id < 4 ^ t,
    let G := pts.filter fun p => p.subId == id
    ∀ p ∈ G, p.coords.length = 0 ∨ Nat.clog 2 G.length + p.coords.length ≤ R - t

/-- Sum of `groupPot` across all `id < M`. -/
@[expose] def totalPot (M : ℕ) (pts : List DomPoint) : ℕ :=
  ((List.range M).map fun id => groupPot (pts.filter fun p => p.subId == id)).sum

/-- Total active point count is bounded by `totalPot M pts`. -/
lemma length_le_totalPot {M : ℕ} {pts : List DomPoint}
    (hsub : ∀ p ∈ pts, p.subId < M) : pts.length ≤ totalPot M pts := by
  have hpart : pts.length = ((List.range M).map fun id => (pts.filter fun p =>
    p.subId == id).length).sum := by
    induction pts with
    | nil =>
      simp only [List.length_nil, List.filter_nil]
      symm; exact List.sum_eq_zero fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    | cons a l ih =>
      have ha : a.subId < M := hsub a (List.mem_cons_self ..)
      have hl : ∀ p ∈ l, p.subId < M := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
      rw [List.length_cons, ih hl]
      have hstep : ∀ xs : List ℕ, xs.Nodup → a.subId ∈ xs →
          (xs.map fun id => ((a :: l).filter fun p => p.subId == id).length).sum =
            (xs.map fun id => (l.filter fun p => p.subId == id).length).sum + 1 := by
        intro xs hnd hmem
        induction xs with
        | nil => cases hmem
        | cons x xs ihx =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hax : a.subId = x
          · subst hax
            have hnot : a.subId ∉ xs := hnd.1
            have hrest : (xs.map fun id => ((a :: l).filter fun p => p.subId == id).length) =
                (xs.map fun id => (l.filter fun p => p.subId == id).length) := by
              refine List.map_congr_left fun y hy => ?_
              have hne : a.subId ≠ y := fun h => hnot (h ▸ hy)
              simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hne,
                Bool.false_eq_true, ↓reduceIte]
            simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, hrest]; omega
          · have hmem' : a.subId ∈ xs := (List.mem_cons.mp hmem).resolve_left hax
            simp only [beq_eq_false_iff_ne.mpr hax, Bool.false_eq_true, ↓reduceIte]
            rw [ihx hnd.2 hmem']; omega
      exact (hstep (List.range M) List.nodup_range (List.mem_range.mpr ha)).symm
  rw [hpart]
  unfold totalPot
  have hle : ∀ xs : List ℕ,
      (xs.map fun id => (pts.filter fun p => p.subId == id).length).sum ≤
        (xs.map fun id => groupPot (pts.filter fun p => p.subId == id)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (length_le_groupPot _) ih
  exact hle (List.range M)


/-- Sort a single `subId` group `G` by `(headCoord, isRed)` (blue before red on ties). -/
private def sortGroup (par : DomPassParams) (G : List DomPoint) : List DomPoint :=
  (List.range (2 ^ (1 + par.bCoord))).flatMap fun u =>
    G.filter fun p =>
      (p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat) == u

/-- Split a single sorted `subId` group `G` into its Bentley children (emitted in order of `G`). -/
private def splitGroupGo (topW : List ℤ) (len : ℕ) : ℕ → List DomPoint → List DomPoint
  | _, [] => []
  | pos, p :: rest => splitEmit topW ⟨len, pos⟩ (.inr p) ++ splitGroupGo topW len (pos + 1) rest

/-- Median-split a sorted `subId` group into its four Bentley children. -/
private def splitGroup (topW : List ℤ) (G : List DomPoint) : List DomPoint :=
  splitGroupGo topW G.length 0 G

private lemma evalBits_domSortKey (par : DomPassParams) (p : DomPoint)
    (hc : (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord)
    (hs : p.subId < 2 ^ par.bSub) :
    evalBits (1 + par.bCoord + par.bSub) (domSortKey par p) =
      p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat +
        2 ^ (1 + par.bCoord) * p.subId := by
  unfold domSortKey
  have hlen1 : (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat).length =
      par.bCoord := length_lowBits _ _
  have h1 : 1 + par.bCoord + par.bSub = (par.bCoord + par.bSub) + 1 := by omega
  have h2 : 2 ^ (1 + par.bCoord) = 2 * 2 ^ par.bCoord := by
    rw [Nat.add_comm 1 par.bCoord, pow_succ']
  rw [h1, evalBits_cons, evalBits_append par.bSub hlen1,
    evalBits_lowBits par.bCoord _ hc, evalBits_lowBits par.bSub _ hs, h2, mul_add]
  cases p.isRed <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> ring

private lemma perm_sortGroup (par : DomPassParams) (G : List DomPoint)
    (hc : ∀ p ∈ G, (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord) :
    (sortGroup par G).Perm G := by
  have hkey (p : DomPoint) (hp : p ∈ G) :
      p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat < 2 ^ (1 + par.bCoord) := by
    have h1 := hc p hp
    have h2 : p.isRed.toNat ≤ 1 := by cases p.isRed <;> decide
    rw [Nat.add_comm 1 par.bCoord, pow_succ']; omega
  -- Equivalence with `radixSortLSB` on the `(1 + bCoord)`-bit key `p.isRed :: BitString.lowBits
  -- ...`.
  let keyed :=
    G.map fun p =>
      (p.isRed :: BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat, p)
  have hperm := (perm_radixSortLSB (1 + par.bCoord) keyed).map Prod.snd
  have hmap : keyed.map Prod.snd = G := by
    dsimp only [keyed]; rw [List.map_map]; exact List.map_id' G
  rw [hmap] at hperm
  have heq : (radixSortLSB (1 + par.bCoord) keyed).map Prod.snd = sortGroup par G := by
    rw [radixSortLSB_eq, List.map_flatMap]
    unfold sortGroup
    refine List.flatMap_congr fun u _ => ?_
    dsimp only [keyed]
    rw [List.filter_map, List.map_map]
    have hf : (G.filter fun p =>
        evalBits (1 + par.bCoord)
          (p.isRed :: BitString.lowBits par.bCoord (p.coords.headD 0 +
            par.coordShift).toNat) == u) =
        G.filter fun p => (p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat) == u := by
      refine List.filter_congr fun p hp => ?_
      have hev : evalBits (1 + par.bCoord)
          (p.isRed :: BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat) =
          p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat := by
        rw [Nat.add_comm 1 par.bCoord, evalBits_cons, evalBits_lowBits par.bCoord _ (hc p hp)]
        cases p.isRed <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> ring
      rw [hev]
    simpa only [Function.comp_def, List.map_id'] using hf
  rwa [heq] at hperm

private lemma sortGroup_sorted (par : DomPassParams) (G : List DomPoint)
    (hc0 : ∀ p ∈ G, 0 ≤ p.coords.headD 0 + par.coordShift)
    (hc : ∀ p ∈ G, (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord) :
    let S := sortGroup par G
    ∀ i j (hi : i < S.length) (hj : j < S.length), i < j →
      S[i].coords.headD 0 < S[j].coords.headD 0 ∨
        (S[i].coords.headD 0 = S[j].coords.headD 0 ∧ (S[i].isRed = false ∨ S[j].isRed = true)) := by
  intro S i j hi hj hij
  -- Every element in bucket `u` has `key = u`, and `flatMap` over `List.range` preserves bucket
  -- order.
  let key (p : DomPoint) : ℕ := p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat
  have hmono : ∀ (N : ℕ) (i j : ℕ)
      (hi : i < ((List.range N).flatMap fun u => G.filter fun p => key p == u).length)
      (hj : j < ((List.range N).flatMap fun u => G.filter fun p => key p == u).length),
      i < j →
      key (((List.range N).flatMap fun u => G.filter fun p => key p == u)[i]) ≤
        key (((List.range N).flatMap fun u => G.filter fun p => key p == u)[j]) := by
    intro N
    induction N with
    | zero => intro i _ hi; simp at hi
    | succ N ih =>
      intro i j hi hj hij
      have hsplit : (List.range (N + 1)).flatMap (fun u => G.filter fun p => key p == u) =
          ((List.range N).flatMap fun u => G.filter fun p => key p == u) ++
            (G.filter fun p => key p == N) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      set L := (List.range N).flatMap fun u => G.filter fun p => key p == u
      set R := G.filter fun p => key p == N
      have hi' : i < (L ++ R).length := hsplit ▸ hi
      have hj' : j < (L ++ R).length := hsplit ▸ hj
      have hgetL (k : ℕ) (hk : k < L.length) : key L[k] < N := by
        have hmem : L[k] ∈ L := List.getElem_mem hk
        obtain ⟨u, hu, huf⟩ := List.mem_flatMap.mp hmem
        have hlt := List.mem_range.mp hu
        have heq := beq_iff_eq.mp (List.mem_filter.mp huf).2
        omega
      have hgetR (k : ℕ) (hk : k < R.length) : key R[k] = N :=
        beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hk)).2
      simp only [hsplit]
      by_cases hiL : i < L.length
      · by_cases hjL : j < L.length
        · rw [List.getElem_append_left hiL, List.getElem_append_left hjL]
          exact ih i j hiL hjL hij
        · rw [List.getElem_append_left hiL, List.getElem_append_right (Nat.le_of_not_lt hjL)]
          rw [hgetR _ (by simp only [List.length_append] at hj'; omega)]
          exact (hgetL i hiL).le
      · have hjR : L.length ≤ j := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hiL), List.getElem_append_right hjR,
          hgetR _ (by simp only [List.length_append] at hi'; omega),
          hgetR _ (by simp only [List.length_append] at hj'; omega)]
  have hle := hmono (2 ^ (1 + par.bCoord)) i j hi hj hij
  have hiG : S[i] ∈ G := (perm_sortGroup par G hc).subset (List.getElem_mem hi)
  have hjG : S[j] ∈ G := (perm_sortGroup par G hc).subset (List.getElem_mem hj)
  have hci := hc0 S[i] hiG
  have hcj := hc0 S[j] hjG
  dsimp only [key, S, sortGroup] at hle
  rcases lt_trichotomy (S[i].coords.headD 0) (S[j].coords.headD 0) with hlt | heq | hgt
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    dsimp only [S, sortGroup] at heq
    rw [heq] at hle
    cases hri : S[i].isRed <;> cases hrj : S[j].isRed
    · exact Or.inl rfl
    · exact Or.inl rfl
    · dsimp only [S, sortGroup] at hri hrj; rw [hri, hrj] at hle; simp at hle
    · exact Or.inr rfl
  · exfalso
    dsimp only [S, sortGroup] at hgt hci hcj
    have hgt' : (S[j].coords.headD 0 + par.coordShift).toNat <
        (S[i].coords.headD 0 + par.coordShift).toNat := by dsimp only [S, sortGroup]; omega
    have hri : S[i].isRed.toNat ≤ 1 := by cases S[i].isRed <;> decide
    have hrj : S[j].isRed.toNat ≤ 1 := by cases S[j].isRed <;> decide
    dsimp only [S, sortGroup] at hgt' hri hrj
    omega

/-- Exact permutation of `splitGroup` on a uniform-dimension internal group `G` (`G.length ≥ 2`)
into its four disjoint Bentley children `C0, C1, C2, C3`. -/
private lemma perm_splitGroup_children (topW : List ℤ) (d' : ℕ) (G : List DomPoint)
    (hlen : 2 ≤ G.length) (hdim : ∀ p ∈ G, p.coords.length = d' + 1) :
    let mid := G.length / 2
    let L := G.take mid
    let R := G.drop mid
    let wj : ℤ := topW.getD d' 0
    let C0 : List DomPoint := L.map fun p => ⟨4 * p.subId, p.isRed, p.coords, p.acc⟩
    let C1 : List DomPoint := R.map fun p => ⟨4 * p.subId + 1, p.isRed, p.coords, p.acc⟩
    let C2 : List DomPoint :=
      (L.filter fun p => !p.isRed).map (fun p => ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩) ++
      (R.filter fun p => p.isRed).map (fun p => ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + wj⟩)
    let C3 : List DomPoint :=
      (L.filter fun p => p.isRed).map (fun p => ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩) ++
      (R.filter fun p => !p.isRed).map (fun p => ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩)
    (splitGroup topW G).Perm (C0 ++ C1 ++ C2 ++ C3) := by
  intro mid L R wj C0 C1 C2 C3
  have hlen_not : ¬ G.length ≤ 1 := by omega
  have hGLR : G = L ++ R := (List.take_append_drop mid G).symm
  have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
  have hgo_append : ∀ (pos : ℕ) (xs ys : List DomPoint),
      splitGroupGo topW G.length pos (xs ++ ys) =
        splitGroupGo topW G.length pos xs ++ splitGroupGo topW G.length (pos + xs.length) ys := by
    intro pos xs ys
    induction xs generalizing pos with
    | nil => simp [splitGroupGo]
    | cons p xs ih =>
      simp only [List.cons_append, splitGroupGo, List.append_assoc, List.length_cons]
      congr 1
      simpa only [Nat.add_assoc, Nat.add_comm 1 xs.length] using ih (pos + 1)
  have hgo_L : ∀ (pos : ℕ) (xs : List DomPoint),
      pos + xs.length ≤ mid → (∀ p ∈ xs, p.coords.length = d' + 1) →
      (splitGroupGo topW G.length pos xs).Perm
        ((xs.map fun p => ⟨4 * p.subId, p.isRed, p.coords, p.acc⟩) ++
         ((xs.filter fun p => !p.isRed).map
           fun p => ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩) ++
         ((xs.filter fun p => p.isRed).map
           fun p => ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩)) := by
    intro pos xs hpos hxs
    induction xs generalizing pos with
    | nil => simp [splitGroupGo]
    | cons p xs ih =>
      have hp := hxs p (List.mem_cons_self ..)
      cases hc : p.coords with
      | nil => rw [hc] at hp; simp at hp
      | cons a rest =>
        have hlt_mid : pos < G.length / 2 := by
          dsimp only [mid] at hpos; simp only [List.length_cons] at hpos; omega
        have htail : p.coords.tail = rest := by rw [hc]; rfl
        have ih' := ih (pos + 1) (by simp only [List.length_cons] at hpos; omega)
          fun q hq => hxs q (List.mem_cons_of_mem _ hq)
        simp only [splitGroupGo, splitEmit, hc, hlen_not, ↓reduceIte, hlt_mid,
          List.map_cons, List.filter_cons]
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, htail]
          refine ((List.Perm.append_left _ ih').trans ?_)
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ List.perm_middle.symm
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, htail]
          refine ((List.Perm.append_left _ ih').trans ?_)
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ (List.perm_middle.symm.trans
            (List.Perm.append_left _ List.perm_middle.symm))
  have hgo_R : ∀ (pos : ℕ) (xs : List DomPoint),
      mid ≤ pos → (∀ p ∈ xs, p.coords.length = d' + 1) →
      (splitGroupGo topW G.length pos xs).Perm
        ((xs.map fun p => ⟨4 * p.subId + 1, p.isRed, p.coords, p.acc⟩) ++
         ((xs.filter fun p => p.isRed).map
           fun p => ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + wj⟩) ++
         ((xs.filter fun p => !p.isRed).map
           fun p => ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩)) := by
    intro pos xs hpos hxs
    induction xs generalizing pos with
    | nil => simp [splitGroupGo]
    | cons p xs ih =>
      have hp := hxs p (List.mem_cons_self ..)
      cases hc : p.coords with
      | nil => rw [hc] at hp; simp at hp
      | cons a rest =>
        have hnot_lt : ¬ pos < G.length / 2 := by dsimp only [mid] at hpos; omega
        have hrest_len : rest.length = d' := by rw [hc, List.length_cons] at hp; omega
        have htail : p.coords.tail = rest := by rw [hc]; rfl
        have ih' := ih (pos + 1) (by omega) fun q hq => hxs q (List.mem_cons_of_mem _ hq)
        simp only [splitGroupGo, splitEmit, hc, hlen_not, ↓reduceIte, hnot_lt,
          hrest_len, wj, List.map_cons, List.filter_cons]
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, htail]
          refine ((List.Perm.append_left _ ih').trans ?_)
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ (List.perm_middle.symm.trans
            (List.Perm.append_left _ List.perm_middle.symm))
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, htail]
          refine ((List.Perm.append_left _ ih').trans ?_)
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ List.perm_middle.symm
  have hsg_lr : splitGroup topW G = splitGroupGo topW G.length 0 (L ++ R) := by
    unfold splitGroup; exact congrArg (splitGroupGo topW G.length 0) hGLR
  rw [hsg_lr, hgo_append, Nat.zero_add, hLlen]
  have hpL := hgo_L 0 L (by omega) fun p hp => hdim p (List.mem_of_mem_take hp)
  have hpR := hgo_R mid R le_rfl fun p hp => hdim p (List.mem_of_mem_drop hp)
  refine (hpL.append hpR).trans ?_
  dsimp only [C0, C1, C2, C3]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  have h1 := List.perm_append_comm_assoc
    ((L.filter fun p => !p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 2) false p.coords.tail p.acc) ++
      (L.filter fun p => p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 3) true p.coords.tail p.acc))
    (R.map (fun p => DomPoint.mk (4 * p.subId + 1) p.isRed p.coords p.acc))
    ((R.filter fun p => p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 2) true p.coords.tail (p.acc + wj)) ++
      (R.filter fun p => !p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 3) false p.coords.tail p.acc))
  simp only [List.append_assoc] at h1
  refine h1.trans (List.Perm.append_left _ (List.Perm.append_left _ ?_))
  exact List.perm_append_comm_assoc _ _ _

/-- Exactness of `splitGroup` on a single sorted uniform-dimension group `G`:
`domPairCount topW P (splitGroup topW G) = domPairCount topW P G`. -/
private lemma domPairCount_map_shift_subId (topW : List ℤ) (P : ℤ → ℤ → Bool) (c : ℕ)
    (xs : List DomPoint) :
    domPairCount topW P (xs.map fun p => ⟨4 * p.subId + c, p.isRed, p.coords, p.acc⟩) =
      domPairCount topW P xs := by
  unfold domPairCount; simp only [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r _ => congrArg List.sum
    (List.map_congr_left fun b _ => ?_))
  refine if_congr (Iff.of_eq (congrArg (· = true) ?_)) rfl rfl
  dsimp only [Function.comp_apply, domPairMatch]
  rw [decide_eq_decide.mpr (show 4 * r.subId + c = 4 * b.subId + c ↔ r.subId = b.subId by omega)]

private lemma splitCross_mem_subId {G : List DomPoint} {id c : ℕ} {mid : ℕ}
    {f₁ f₂ : DomPoint → Bool} {g₁ g₂ : DomPoint → DomPoint}
    (hid : ∀ p ∈ G, p.subId = id)
    (hg₁ : ∀ q, (g₁ q).subId = 4 * q.subId + c) (hg₂ : ∀ q, (g₂ q).subId = 4 * q.subId + c) :
    ∀ p ∈ ((G.take mid).filter f₁).map g₁ ++ ((G.drop mid).filter f₂).map g₂,
      p.subId = 4 * id + c := fun p hp => by
  rcases List.mem_append.mp hp with h | h <;>
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      first
      | rw [hg₁ q, hid q (List.mem_of_mem_take (List.mem_filter.mp hq).1)]
      | rw [hg₂ q, hid q (List.mem_of_mem_drop (List.mem_filter.mp hq).1)]

private lemma splitCross_mem_length {G : List DomPoint} {d' mid : ℕ}
    {f₁ f₂ : DomPoint → Bool} {g₁ g₂ : DomPoint → DomPoint}
    (hG_d : ∀ p ∈ G, p.coords.length = d' + 1)
    (hg₁ : ∀ q, (g₁ q).coords = q.coords.tail) (hg₂ : ∀ q, (g₂ q).coords = q.coords.tail) :
    ∀ p ∈ ((G.take mid).filter f₁).map g₁ ++ ((G.drop mid).filter f₂).map g₂,
      p.coords.length = d' := fun p hp => by
  rcases List.mem_append.mp hp with h | h <;>
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have hqd := hG_d q (by first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
                                   | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1)
      first
      | simp only [hg₁ q, List.length_tail, hqd, Nat.add_sub_cancel]
      | simp only [hg₂ q, List.length_tail, hqd, Nat.add_sub_cancel]

private lemma domPairCount_splitGroup_eq (topW : List ℤ) (P : ℤ → ℤ → Bool) (_par : DomPassParams)
    (id d : ℕ) (G : List DomPoint)
    (hid : ∀ p ∈ G, p.subId = id) (hdim : ∀ p ∈ G, p.coords.length = d)
    (hsort : ∀ i j (hi : i < G.length) (hj : j < G.length), i < j →
      G[i].coords.headD 0 < G[j].coords.headD 0 ∨
        (G[i].coords.headD 0 = G[j].coords.headD 0 ∧ (G[i].isRed = false ∨ G[j].isRed = true))) :
    domPairCount topW P (splitGroup topW G) = domPairCount topW P G := by
  -- Express `splitGroup topW G` as a permutation of the 4 disjoint child lists (`4*id + 0..3`).
  rcases d with _ | d'
  · -- Leaf case `d = 0`: every `p ∈ G` has `p.coords = []`, mapped to
    -- `⟨4 * p.subId, p.isRed, [], p.acc⟩`.
    have hgo : ∀ (pos : ℕ) (xs : List DomPoint),
        (∀ p ∈ xs, p.coords = []) →
        splitGroupGo topW G.length pos xs = xs.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ := by
      intro pos xs hnil
      induction xs generalizing pos with
      | nil => rfl
      | cons p xs ih =>
        have hp0 : p.coords = [] := hnil p (List.mem_cons_self ..)
        simp only [splitGroupGo, splitEmit, hp0, List.singleton_append, List.map_cons,
          ih (pos + 1) fun q hq => hnil q (List.mem_cons_of_mem _ hq)]
    have hsg : splitGroup topW G = G.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ :=
      hgo 0 G fun p hp => List.eq_nil_of_length_eq_zero (hdim p hp)
    rw [hsg]
    unfold domPairCount
    simp only [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    have hr0 : r.coords = [] := List.eq_nil_of_length_eq_zero (hdim r hr)
    have hb0 : b.coords = [] := List.eq_nil_of_length_eq_zero (hdim b hb)
    simp only [Function.comp_apply, domPairMatch, hr0, hb0, domScore,
      show (4 * r.subId = 4 * b.subId) ↔ (r.subId = b.subId) by omega]
  · -- Internal case `d = d' + 1`.
    by_cases hlen : G.length ≤ 1
    · -- Singleton or empty: zero `(red, blue)` pairs and `splitGroup` returns `[]`.
      have hgo : ∀ (pos : ℕ) (xs : List DomPoint), (∀ p ∈ xs, p.coords.length = d' + 1) →
          splitGroupGo topW G.length pos xs = [] := by
        intro pos xs hxs
        induction xs generalizing pos with
        | nil => rfl
        | cons p xs ih =>
          have hp := hxs p (List.mem_cons_self ..)
          cases hc : p.coords with
          | nil => rw [hc] at hp; simp at hp
          | cons a rest =>
            simp only [splitGroupGo, splitEmit, hc, hlen, ↓reduceIte, List.nil_append]
            exact ih (pos + 1) fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      rw [splitGroup, hgo 0 G hdim]
      unfold domPairCount
      rcases G with _ | ⟨p, _ | ⟨q, t⟩⟩
      · rfl
      · simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, domPairMatch]
        cases p.isRed <;> rfl
      · simp at hlen
    · -- `G.length ≥ 2`: split `G = L ++ R` at `mid = G.length / 2`.
      set mid := G.length / 2
      let L := G.take mid
      let R := G.drop mid
      have hGLR : G = L ++ R := (List.take_append_drop mid G).symm
      have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
      let wj : ℤ := topW.getD d' 0
      let C0 : List DomPoint := L.map fun p => ⟨4 * p.subId, p.isRed, p.coords, p.acc⟩
      let C1 : List DomPoint := R.map fun p => ⟨4 * p.subId + 1, p.isRed, p.coords, p.acc⟩
      let C2 : List DomPoint :=
        (L.filter fun p => !p.isRed).map (fun p =>
          ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩) ++
        (R.filter fun p => p.isRed).map (fun p =>
          ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + wj⟩)
      let C3 : List DomPoint :=
        (L.filter fun p => p.isRed).map (fun p => ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩) ++
        (R.filter fun p => !p.isRed).map (fun p => ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩)
      have hperm_all : (splitGroup topW G).Perm (C0 ++ C1 ++ C2 ++ C3) :=
        perm_splitGroup_children topW d' G (by omega) hdim
      rw [domPairCount_perm topW P hperm_all]
      -- Disjoint `subId`s: `4*id`, `4*id+1`, `4*id+2`, `4*id+3`.
      have hC0_id : ∀ p ∈ C0, p.subId = 4 * id := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; dsimp only; rw [hid q (List.mem_of_mem_take hq)]
      have hC1_id : ∀ p ∈ C1, p.subId = 4 * id + 1 := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; dsimp only; rw [hid q (List.mem_of_mem_drop hq)]
      have hC2_id : ∀ p ∈ C2, p.subId = 4 * id + 2 :=
        splitCross_mem_subId hid (fun _ => rfl) (fun _ => rfl)
      have hC3_id : ∀ p ∈ C3, p.subId = 4 * id + 3 :=
        splitCross_mem_subId hid (fun _ => rfl) (fun _ => rfl)
      rw [domPairCount_append_disjoint topW P (fun p hp q hq => by
            rcases List.mem_append.mp hp with h12 | h2
            · rcases List.mem_append.mp h12 with h0 | h1
              · rw [hC0_id p h0, hC3_id q hq]; omega
              · rw [hC1_id p h1, hC3_id q hq]; omega
            · rw [hC2_id p h2, hC3_id q hq]; omega),
          domPairCount_append_disjoint topW P (fun p hp q hq => by
            rcases List.mem_append.mp hp with h0 | h1
            · rw [hC0_id p h0, hC2_id q hq]; omega
            · rw [hC1_id p h1, hC2_id q hq]; omega),
          domPairCount_append_disjoint topW P (fun p hp q hq => by
            rw [hC0_id p hp, hC1_id q hq]; omega)]
      -- Now evaluate each of the 4 child counts vs the 4 quadrants of `(L ++ R) × (L ++ R)`.
      let pairSum (A B : List DomPoint) : ℕ :=
        (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum
      have hG_quad : domPairCount topW P G =
          pairSum L L + pairSum R R + pairSum R L + pairSum L R := by
        conv_lhs => rw [hGLR]
        unfold domPairCount pairSum
        simp only [List.map_append, List.sum_append]
        have hadd (A B C : List DomPoint) :
            (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum +
              (C.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum =
            (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum +
            (A.map fun r => (C.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum := by
          induction A with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
        rw [hadd L L R, hadd R L R]; omega
      have hC0_eq : domPairCount topW P C0 = pairSum L L :=
        domPairCount_map_shift_subId topW P 0 L
      have hC1_eq : domPairCount topW P C1 = pairSum R R :=
        domPairCount_map_shift_subId topW P 1 R
      -- Cross 2 (`R_red × L_blue`): every `b ∈ L` precedes every `r ∈ R`, so `b.head ≤ r.head`!
      have hLR_le : ∀ b ∈ L, ∀ r ∈ R, b.coords.headD 0 ≤ r.coords.headD 0 := by
        intro b hb r hr
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        have hiG : i < G.length := by rw [hLlen] at hi; omega
        have hjG : mid + j < G.length := by simp only [R, List.length_drop] at hj; omega
        have hb_eq : L[i] = G[i] := List.getElem_take
        have hr_eq : R[j] = G[mid + j] := List.getElem_drop
        rw [hb_eq, hr_eq]
        rcases hsort i (mid + j) hiG hjG (by rw [hLlen] at hi; omega) with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      -- Cross 3 (`L_red × R_blue`): every `r ∈ L` with `r.isRed = true` precedes `b ∈ R` with
      -- `b.isRed = false`,
      -- so blue-before-red guarantees STRICT `r.head < b.head`!
      have hLR_lt : ∀ r ∈ L, r.isRed = true → ∀ b ∈ R, b.isRed = false →
          r.coords.headD 0 < b.coords.headD 0 := by
        intro r hr hrT b hb hbF
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        have hiG : i < G.length := by rw [hLlen] at hi; omega
        have hjG : mid + j < G.length := by simp only [R, List.length_drop] at hj; omega
        have hr_eq : L[i] = G[i] := List.getElem_take
        have hb_eq : R[j] = G[mid + j] := List.getElem_drop
        rw [hr_eq] at hrT ⊢; rw [hb_eq] at hbF ⊢
        rcases hsort i (mid + j) hiG hjG (by rw [hLlen] at hi; omega) with hlt | ⟨_, hcol⟩
        · exact hlt
        · simp [hrT, hbF] at hcol
      have hsum_filter (A : List DomPoint) (q : DomPoint → Bool) (f : DomPoint → ℕ)
          (hz : ∀ x ∈ A, q x = false → f x = 0) :
          ((A.filter q).map f).sum = (A.map f).sum := by
        induction A with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases hqa : q a
          · simp only [Bool.false_eq_true, ↓reduceIte, hz a (List.mem_cons_self ..) hqa, zero_add]
            exact ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
          · simp only [↓reduceIte, List.map_cons, List.sum_cons]
            rw [ih fun x hx => hz x (List.mem_cons_of_mem _ hx)]
      have hcomm (X Y : List DomPoint) :
          domPairCount topW P (X ++ Y) = domPairCount topW P (Y ++ X) := by
        unfold domPairCount
        simp only [List.map_append, List.sum_append]
        rw [add_comm]
        congr 1 <;> exact congrArg List.sum (List.map_congr_left fun _ _ => add_comm _ _)
      have hcross (A B : List DomPoint) (off : ℕ) (δ : ℤ)
          (hmatch : ∀ r ∈ A, r.isRed = true → ∀ b ∈ B, b.isRed = false →
            r.acc + δ + domScore topW r.coords.tail b.coords.tail =
              r.acc + domScore topW r.coords b.coords) :
          domPairCount topW P
            ((A.filter fun p => p.isRed).map
                (fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩) ++
              (B.filter fun p => !p.isRed).map
                (fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)) =
            pairSum A B := by
        unfold domPairCount
        simp only [List.map_append, List.sum_append]
        have hzero_blue : ∀ l : List DomPoint,
            ((List.map (fun p => DomPoint.mk (4 * p.subId + off) false p.coords.tail p.acc)
              (B.filter fun p => !p.isRed)).map fun r =>
              (l.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum = 0 := fun l =>
          List.sum_eq_zero fun x hx => by
            obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hx
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
            exact List.sum_eq_zero fun y hy => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
              simp only [domPairMatch, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
        have hzb := hzero_blue
          ((A.filter fun p => p.isRed).map (fun p =>
            ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩) ++
            (B.filter fun p => !p.isRed).map (fun p =>
              ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩))
        simp only [List.map_append, List.sum_append] at hzb
        rw [hzb, add_zero]
        have hzero_red (r : DomPoint) :
            (((A.filter fun p => p.isRed).map fun p =>
              DomPoint.mk (4 * p.subId + off) true p.coords.tail (p.acc + δ)).map fun b =>
              if domPairMatch topW P r b then 1 else 0).sum = 0 :=
          List.sum_eq_zero fun y hy => by
            obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hy
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
            simp only [domPairMatch, Bool.not_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
        simp_rw [hzero_red, zero_add, List.map_map]
        have hinner_eq (r : DomPoint) (hrA : r ∈ A) (hrT : r.isRed = true) :
            (((B.filter fun p => !p.isRed).map
              ((fun b => if domPairMatch topW P
                ⟨4 * r.subId + off, true, r.coords.tail, r.acc + δ⟩ b then 1 else 0) ∘
                fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)).sum) =
            (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum := by
          have hmap_eq : ((B.filter fun p => !p.isRed).map
              ((fun b => if domPairMatch topW P
                ⟨4 * r.subId + off, true, r.coords.tail, r.acc + δ⟩ b then 1 else 0) ∘
                fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)) =
              (B.filter fun p => !p.isRed).map
                fun b => if domPairMatch topW P r b then 1 else 0 := by
            refine List.map_congr_left fun b hb => ?_
            have hbB : b ∈ B := (List.mem_filter.mp hb).1
            have hbF : b.isRed = false := by
              have h1 := (List.mem_filter.mp hb).2; cases hb_c : b.isRed <;> simp_all
            have hscore := hmatch r hrA hrT b hbB hbF
            simp only [Function.comp_apply, domPairMatch, hrT, hbF, Bool.not_false, Bool.and_true,
              hscore, show (4 * r.subId + off = 4 * b.subId + off) ↔ (r.subId = b.subId) by omega]
          rw [hmap_eq]
          exact hsum_filter B (fun p => !p.isRed) _ fun b _ hbT => by
            have hbT' : b.isRed = true := by cases h : b.isRed <;> simp_all
            simp only [domPairMatch, hbT', Bool.not_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
        have houter_eq : ((A.filter fun p => p.isRed).map
            ((fun r => ((B.filter fun p => !p.isRed).map
              ((fun b => if domPairMatch topW P r b then 1 else 0) ∘
                fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)).sum) ∘
              fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩)) =
            (A.filter fun p => p.isRed).map
              fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum :=
          List.map_congr_left fun r hr =>
            hinner_eq r (List.mem_filter.mp hr).1 (List.mem_filter.mp hr).2
        rw [houter_eq]
        exact hsum_filter A (fun p => p.isRed) _ fun r _ hrF =>
          List.sum_eq_zero fun y hy => by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
            simp only [domPairMatch, hrF, Bool.and_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte]
      have hC2_eq : domPairCount topW P C2 = pairSum R L := by
        dsimp only [C2]; rw [hcomm]
        refine hcross R L 2 wj fun r hrR _ b hbL _ => ?_
        have hle_hd := hLR_le b hbL r hrR
        have hr_dim := hdim r (List.mem_of_mem_drop hrR)
        have hb_dim := hdim b (List.mem_of_mem_take hbL)
        cases hrc : r.coords with
        | nil => rw [hrc] at hr_dim; simp at hr_dim
        | cons ra rrest =>
          cases hbc : b.coords with
          | nil => rw [hbc] at hb_dim; simp at hb_dim
          | cons ba brest =>
            have hrlen : rrest.length = d' := by rw [hrc, List.length_cons] at hr_dim; omega
            rw [hrc, hbc] at hle_hd; simp only [List.headD_cons] at hle_hd
            simp only [List.tail_cons, domScore, hle_hd, ↓reduceIte, hrlen, wj]; ring
      have hC3_eq : domPairCount topW P C3 = pairSum L R := by
        have hC3' : C3 =
            (L.filter fun p => p.isRed).map (fun p => ⟨4 * p.subId + 3, true, p.coords.tail,
              p.acc + 0⟩) ++
            (R.filter fun p => !p.isRed).map (fun p => ⟨4 * p.subId + 3, false, p.coords.tail,
              p.acc⟩) := by simp only [C3, add_zero]
        rw [hC3']
        refine hcross L R 3 0 fun r hrL hrT b hbR hbF => ?_
        have hlt_hd := hLR_lt r hrL hrT b hbR hbF
        have hr_dim := hdim r (List.mem_of_mem_take hrL)
        have hb_dim := hdim b (List.mem_of_mem_drop hbR)
        cases hrc : r.coords with
        | nil => rw [hrc] at hr_dim; simp at hr_dim
        | cons ra rrest =>
          cases hbc : b.coords with
          | nil => rw [hbc] at hb_dim; simp at hb_dim
          | cons ba brest =>
            rw [hrc, hbc] at hlt_hd; simp only [List.headD_cons] at hlt_hd
            have hnot_le : ¬ (ba ≤ ra) := not_le.mpr hlt_hd
            simp only [List.tail_cons, domScore, hnot_le, ↓reduceIte, add_zero, zero_add]
      rw [hC0_eq, hC1_eq, hC2_eq, hC3_eq, hG_quad]

private lemma computeRunLengths_groups (groups : List (ℕ × List DomPoint))
    (hnd : (groups.map Prod.fst).Nodup)
    (hmem : ∀ g ∈ groups, ∀ p ∈ g.2, p.subId = g.1) :
    computeRunLengths (groups.flatMap Prod.snd) =
      (groups.filter fun g => !g.2.isEmpty).map fun g => (g.1, g.2.length) := by
  -- Prove generalized lemma for `computeRunLengths.go st (xs.map some ++ [none])`!
  have hgo_same : ∀ (id cnt : ℕ) (xs : List DomPoint) (tail : List (Option DomPoint)),
      (∀ p ∈ xs, p.subId = id) →
      computeRunLengths.go ⟨true, id, cnt⟩ (xs.map some ++ tail) =
        computeRunLengths.go ⟨true, id, cnt + xs.length⟩ tail := by
    intro id cnt xs tail hxs
    induction xs generalizing cnt with
    | nil => simp
    | cons p xs ih =>
      have hp : p.subId = id := hxs p (List.mem_cons_self ..)
      simp only [List.map_cons, List.cons_append, computeRunLengths.go, runLenEmit, runLenNext,
        hp, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.nil_append, List.length_cons]
      simpa only [Nat.add_assoc, Nat.add_comm 1 xs.length] using
        ih (cnt + 1) fun q hq => hxs q (List.mem_cons_of_mem _ hq)
  have hgo_groups : ∀ (gs : List (ℕ × List DomPoint)) (st : RunLenState),
      (gs.map Prod.fst).Nodup →
      (∀ g ∈ gs, ∀ p ∈ g.2, p.subId = g.1) →
      (st.hasCur = true → st.curId ∉ gs.map Prod.fst) →
      computeRunLengths.go st ((gs.flatMap Prod.snd).map some ++ [none]) =
        (if st.hasCur then [(st.curId, st.curCnt)] else []) ++
          (gs.filter fun g => !g.2.isEmpty).map fun g => (g.1, g.2.length) := by
    intro gs
    induction gs with
    | nil =>
      intro st _ _ _
      simp only [List.flatMap_nil, List.map_nil, List.nil_append, computeRunLengths.go, runLenEmit,
        List.filter_nil, List.append_nil]
    | cons g gs ih =>
      intro st hndg hmemg hnot
      rw [List.map_cons, List.nodup_cons] at hndg
      simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.filter_cons]
      cases hg : g.2 with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.isEmpty_nil, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact ih st hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx))
          (fun h => fun hm => hnot h (List.mem_cons_of_mem _ hm))
      | cons p ps =>
        have hp_id : p.subId = g.1 := hmemg g (List.mem_cons_self ..) p (hg ▸ List.mem_cons_self ..)
        have hps_id : ∀ q ∈ ps, q.subId = g.1 := fun q hq =>
          hmemg g (List.mem_cons_self ..) q (hg ▸ List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.cons_append, computeRunLengths.go, List.isEmpty_cons,
          Bool.not_false, ↓reduceIte]
        have hne_st : st.hasCur = true → p.subId ≠ st.curId := fun h heq =>
          hnot h (heq ▸ hp_id ▸ List.mem_cons_self ..)
        cases hhas : st.hasCur
        · simp only [runLenEmit, runLenNext, hhas, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, hp_id, hg, List.length_cons]
          rw [hgo_same g.1 1 ps _ hps_id, Nat.add_comm 1 ps.length]
          have hih := ih ⟨true, g.1, ps.length + 1⟩ hndg.2
            (fun x hx => hmemg x (List.mem_cons_of_mem _ hx)) (fun _ => hndg.1)
          simpa only [↓reduceIte, List.singleton_append] using hih
        · have hne : g.1 ≠ st.curId := hp_id ▸ hne_st hhas
          simp only [runLenEmit, runLenNext, hhas, hp_id, Bool.true_and,
            beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, List.singleton_append,
            hg, List.length_cons]
          congr 1
          rw [hgo_same g.1 1 ps _ hps_id, Nat.add_comm 1 ps.length]
          have hih := ih ⟨true, g.1, ps.length + 1⟩ hndg.2
            (fun x hx => hmemg x (List.mem_cons_of_mem _ hx)) (fun _ => hndg.1)
          simpa only [↓reduceIte, List.singleton_append] using hih
  simpa only [computeRunLengths, Bool.false_eq_true, ↓reduceIte, List.nil_append] using
    hgo_groups groups ⟨false, 0, 0⟩ hnd hmem (fun h => by cases h)

/-- Structural factorization of `bentleyPass`: every pass decomposes cleanly as a disjoint
`flatMap` of `splitGroup ∘ sortGroup` over all `id < 2 ^ par.bSub`. -/
private lemma bentleyPass_eq_flatMap_splitGroup (par : DomPassParams) (pts : List DomPoint)
    (hsub : ∀ p ∈ pts, p.subId < 2 ^ par.bSub)
    (hc : ∀ p ∈ pts, (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord) :
    bentleyPass par pts =
      (List.range (2 ^ par.bSub)).flatMap fun id =>
        splitGroup par.topWeights (sortGroup par (pts.filter fun p => p.subId == id)) := by
  unfold bentleyPass
  dsimp only
  let grp (id : ℕ) : List DomPoint := sortGroup par (pts.filter fun p => p.subId == id)
  -- Step 1: `sorted` equals `(List.range (2 ^ par.bSub)).flatMap grp`.
  have hsorted :
      ((radixSortLSB (1 + par.bCoord + par.bSub) (pts.map fun p => (domSortKey par p, p))).map
        Prod.snd) = (List.range (2 ^ par.bSub)).flatMap grp := by
    rw [radixSortLSB_eq, List.map_flatMap]
    -- Split `List.range (2 ^ (1 + bCoord + bSub))` into `id < 2 ^ bSub` and `u < 2 ^ (1 + bCoord)`.
    have hpow : 2 ^ (1 + par.bCoord + par.bSub) = 2 ^ par.bSub * 2 ^ (1 + par.bCoord) := by
      rw [← pow_add, Nat.add_comm]
    have hrange_mul : ∀ A B : ℕ,
        List.range (A * B) = (List.range A).flatMap fun a => (List.range B).map fun b =>
          a * B + b := by
      intro A B
      induction A with
      | zero => simp
      | succ A ih =>
        rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append,
          List.flatMap_singleton]
    rw [hpow, hrange_mul, List.flatMap_assoc]
    refine List.flatMap_congr fun id hid => ?_
    have hid_lt : id < 2 ^ par.bSub := List.mem_range.mp hid
    rw [List.flatMap_map]
    unfold grp sortGroup
    refine List.flatMap_congr fun u hu => ?_
    have hu_lt : u < 2 ^ (1 + par.bCoord) := List.mem_range.mp hu
    rw [List.filter_map, List.map_map, List.filter_filter]
    have hf : (pts.filter fun p => evalBits (1 + par.bCoord + par.bSub) (domSortKey par p) ==
          id * 2 ^ (1 + par.bCoord) + u) =
        (pts.filter fun p =>
          ((p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat) == u) &&
            (p.subId == id)) := by
      refine List.filter_congr fun p hp => ?_
      rw [evalBits_domSortKey par p (hc p hp) (hsub p hp)]
      have hkey_lt : p.isRed.toNat + 2 * (p.coords.headD 0 + par.coordShift).toNat <
          2 ^ (1 + par.bCoord) := by
        have h1 := hc p hp
        have h2 : p.isRed.toNat ≤ 1 := by cases p.isRed <;> decide
        rw [Nat.add_comm 1 par.bCoord, pow_succ']; omega
      rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        have hdiv := congrArg (· / 2 ^ (1 + par.bCoord)) h
        have hmod := congrArg (· % 2 ^ (1 + par.bCoord)) h
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hkey_lt, zero_add,
          Nat.mul_comm id (2 ^ (1 + par.bCoord)), Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hu_lt, add_zero] at hdiv
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkey_lt,
          Nat.mul_comm id (2 ^ (1 + par.bCoord)), Nat.mul_add_mod,
          Nat.mod_eq_of_lt hu_lt] at hmod
        exact ⟨hmod, hdiv⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
    simpa only [Function.comp_def, List.map_id'] using hf
  rw [hsorted]
  -- Step 2: `computeRunLengths` emits `(id, (grp id).length)` for each nonempty `grp id`.
  let groups : List (ℕ × List DomPoint) := (List.range (2 ^ par.bSub)).map fun id => (id, grp id)
  have hflat : (List.range (2 ^ par.bSub)).flatMap grp = groups.flatMap Prod.snd := by
    dsimp only [groups]; rw [List.flatMap_map]
  have hgrp_id : ∀ id, ∀ p ∈ grp id, p.subId = id := fun id p hp => by
    have hmem := (perm_sortGroup par (pts.filter fun q => q.subId == id)
      (fun q hq => hc q (List.mem_filter.mp hq).1)).subset hp
    exact beq_iff_eq.mp (List.mem_filter.mp hmem).2
  have hrls : computeRunLengths ((List.range (2 ^ par.bSub)).flatMap grp) =
      ((List.range (2 ^ par.bSub)).filter fun id => !(grp id).isEmpty).map
        fun id => (id, (grp id).length) := by
    have hnd_g : (groups.map Prod.fst).Nodup := by
      dsimp only [groups]; rw [List.map_map]
      simpa only [Function.comp_def, List.map_id'] using List.nodup_range (n := 2 ^ par.bSub)
    rw [hflat, computeRunLengths_groups groups hnd_g
      (fun g hg p hp => by
        obtain ⟨id, _, rfl⟩ := List.mem_map.mp hg; exact hgrp_id id p hp)]
    dsimp only [groups]; rw [List.filter_map, List.map_map]; rfl
  rw [hrls]
  -- Step 3: `radixSortLSB (1 + bSub)` merges each header immediately before its `grp id`!
  let hdrItems : List (List Bool × Sum ℕ DomPoint) :=
    (((List.range (2 ^ par.bSub)).filter fun id => !(grp id).isEmpty).map
      fun id => (id, (grp id).length)).map fun q =>
        (false :: BitString.lowBits par.bSub q.1, Sum.inl q.2)
  let ptItems : List (List Bool × Sum ℕ DomPoint) :=
    ((List.range (2 ^ par.bSub)).flatMap grp).map fun p =>
      (true :: BitString.lowBits par.bSub p.subId, Sum.inr p)
  have hmerged : ((radixSortLSB (1 + par.bSub) (hdrItems ++ ptItems)).map Prod.snd) =
      (List.range (2 ^ par.bSub)).flatMap fun id =>
        if (grp id).isEmpty then [] else Sum.inl (grp id).length :: (grp id).map Sum.inr := by
    rw [radixSortLSB_eq, List.map_flatMap]
    have hpow : 2 ^ (1 + par.bSub) = 2 ^ par.bSub * 2 := by rw [Nat.add_comm 1 par.bSub, pow_succ]
    have hrange2 : ∀ A : ℕ, List.range (A * 2) =
        (List.range A).flatMap fun a => [2 * a, 2 * a + 1] := by
      intro A; induction A with
      | zero => simp
      | succ A ih =>
        rw [Nat.succ_mul, List.range_add, ih]
        conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have : List.range 2 = [0, 1] := rfl
        rw [this]; simp only [List.map_cons, List.map_nil, add_zero]; ring_nf
    rw [hpow, hrange2, List.flatMap_assoc]
    refine List.flatMap_congr fun id hid => ?_
    have hid_lt : id < 2 ^ par.bSub := List.mem_range.mp hid
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      List.map_append]
    -- Even bucket `2 * id`: matches `hdrItems` at `id` (if nonempty) and 0 `ptItems`.
    have hev_hdr (q : ℕ × ℕ) (hq : q.1 < 2 ^ par.bSub) :
        evalBits (1 + par.bSub) (false :: BitString.lowBits par.bSub q.1) = 2 * q.1 := by
      rw [Nat.add_comm 1 par.bSub, evalBits_cons, evalBits_lowBits par.bSub _ hq]; simp
    have hev_pt (p : DomPoint) (hp : p.subId < 2 ^ par.bSub) :
        evalBits (1 + par.bSub) (true :: BitString.lowBits par.bSub p.subId) = 2 * p.subId + 1 := by
      rw [Nat.add_comm 1 par.bSub, evalBits_cons, evalBits_lowBits par.bSub _ hp]; rfl
    have hpt_even : (ptItems.filter fun x => evalBits (1 + par.bSub) x.1 == 2 * id) = [] := by
      refine List.filter_eq_nil_iff.mpr fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨id', hid', hpg⟩ := List.mem_flatMap.mp hp
      have hp_lt : p.subId < 2 ^ par.bSub := by
        rw [hgrp_id id' p hpg]; exact List.mem_range.mp hid'
      rw [hev_pt p hp_lt]; simp only [beq_iff_eq]; omega
    have hhdr_odd : (hdrItems.filter fun x => evalBits (1 + par.bSub) x.1 == 2 * id + 1) = [] := by
      refine List.filter_eq_nil_iff.mpr fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨id', hid', rfl⟩ := List.mem_map.mp hq
      have hq_lt : id' < 2 ^ par.bSub := List.mem_range.mp (List.mem_filter.mp hid').1
      rw [hev_hdr (id', (grp id').length) hq_lt]; simp only [beq_iff_eq]; omega
    have hhdr_even : (hdrItems.filter fun x => evalBits (1 + par.bSub) x.1 == 2 * id).map Prod.snd =
        if (grp id).isEmpty then [] else [Sum.inl (grp id).length] := by
      dsimp only [hdrItems]
      rw [List.map_map, List.filter_map, List.map_map, List.filter_filter]
      have hf : ((List.range (2 ^ par.bSub)).filter fun k =>
            (evalBits (1 + par.bSub) (false :: BitString.lowBits par.bSub k) == 2 * id) &&
              !(grp k).isEmpty) =
          if (grp id).isEmpty then [] else [id] := by
        have hf2 : ((List.range (2 ^ par.bSub)).filter fun k =>
            (evalBits (1 + par.bSub) (false :: BitString.lowBits par.bSub k) == 2 * id) &&
              !(grp k).isEmpty) =
            (List.range (2 ^ par.bSub)).filter fun k => (k == id) && !(grp k).isEmpty := by
          refine List.filter_congr fun k hk => ?_
          rw [hev_hdr (k, 0) (List.mem_range.mp hk), Bool.eq_iff_iff, Bool.and_eq_true,
            Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        rw [hf2]
        cases hemp : (grp id).isEmpty
        · exact list_range_filter_unique hid_lt _ (by simp [hemp])
            (fun j _ hne => by simp [beq_eq_false_iff_ne.mpr hne])
        · refine List.filter_eq_nil_iff.mpr fun j _ => ?_
          by_cases hji : j = id
          · subst hji; simp [hemp]
          · simp [beq_eq_false_iff_ne.mpr hji]
      change (((List.range (2 ^ par.bSub)).filter fun k =>
            (evalBits (1 + par.bSub) (false :: BitString.lowBits par.bSub k) == 2 * id) &&
              !(grp k).isEmpty).map fun k => Sum.inl (grp k).length) = _
      rw [hf]
      cases (grp id).isEmpty <;> rfl
    have hpt_odd : (ptItems.filter fun x =>
      evalBits (1 + par.bSub) x.1 == 2 * id + 1).map Prod.snd =
        (grp id).map Sum.inr := by
      dsimp only [ptItems]
      rw [List.filter_map, List.map_map, List.filter_flatMap]
      have hfm : ((List.range (2 ^ par.bSub)).flatMap fun k =>
            (grp k).filter fun p =>
              evalBits (1 + par.bSub) (true :: BitString.lowBits par.bSub p.subId) ==
              2 * id + 1) = grp id := by
        have hstep : ((List.range (2 ^ par.bSub)).flatMap fun k =>
              (grp k).filter fun p =>
                evalBits (1 + par.bSub) (true :: BitString.lowBits par.bSub p.subId) ==
                2 * id + 1) =
            (List.range (2 ^ par.bSub)).flatMap fun k => if k = id then grp k else [] := by
          refine List.flatMap_congr fun k hk => ?_
          by_cases hki : k = id
          · subst hki
            simp only [↓reduceIte]
            refine List.filter_eq_self.mpr fun p hp => ?_
            rw [hev_pt p (by rw [hgrp_id k p hp]; exact hid_lt), hgrp_id k p hp]; simp
          · simp only [hki, ↓reduceIte]
            refine List.filter_eq_nil_iff.mpr fun p hp => ?_
            rw [hev_pt p (by rw [hgrp_id k p hp]; exact List.mem_range.mp hk), hgrp_id k p hp]
            simp only [beq_iff_eq]; omega
        rw [hstep]
        have huniq := list_range_filter_unique hid_lt (fun k => decide (k = id))
          (by simp) (fun j _ hne => by simp [hne])
        have hfm2 : ∀ xs : List ℕ, (xs.flatMap fun k => if k = id then grp k else []) =
            (xs.filter fun k => decide (k = id)).flatMap grp := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.filter_cons]
            by_cases hx : x = id
            · simp only [hx, ↓reduceIte, decide_true, List.flatMap_cons, ih]
            · simp only [hx, ↓reduceIte, decide_false, Bool.false_eq_true, List.nil_append, ih]
        rw [hfm2, huniq, List.flatMap_singleton]
      simpa only [Function.comp_def] using congrArg (List.map Sum.inr) hfm
    rw [hpt_even, hhdr_odd, List.map_nil, List.append_nil, List.nil_append, hhdr_even, hpt_odd]
    cases hemp : (grp id).isEmpty
    · rfl
    · rw [List.isEmpty_iff.mp hemp]; rfl
  rw [hmerged]
  -- Step 4: `runSplitStream` processes each `Sum.inl len :: grp.map Sum.inr` as `splitGroup`!
  have hsplit_one (G : List DomPoint) (st0 : SplitState) (rest : List (Sum ℕ DomPoint)) :
      runSplitStream.go par.topWeights st0 ((Sum.inl G.length :: G.map Sum.inr) ++ rest) =
        splitGroup par.topWeights G ++
          runSplitStream.go par.topWeights ⟨G.length, G.length⟩ rest := by
    have hgo : ∀ (pos : ℕ) (xs : List DomPoint),
        runSplitStream.go par.topWeights ⟨G.length, pos⟩ (xs.map Sum.inr ++ rest) =
          splitGroupGo par.topWeights G.length pos xs ++
            runSplitStream.go par.topWeights ⟨G.length, pos + xs.length⟩ rest := by
      intro pos xs
      induction xs generalizing pos with
      | nil => simp [splitGroupGo]
      | cons p xs ih =>
        simp only [List.map_cons, List.cons_append, runSplitStream.go, splitNext, splitGroupGo,
          List.append_assoc, List.length_cons]
        congr 1
        simpa only [Nat.add_assoc, Nat.add_comm 1 xs.length] using ih (pos + 1)
    unfold splitGroup
    simp only [List.cons_append, runSplitStream.go, splitEmit, splitNext, List.nil_append]
    simpa only [Nat.zero_add] using hgo 0 G
  have hsplit_all : ∀ (xs : List ℕ) (st : SplitState),
      runSplitStream.go par.topWeights st
        (xs.flatMap fun id =>
          if (grp id).isEmpty then [] else Sum.inl (grp id).length :: (grp id).map Sum.inr) =
      xs.flatMap fun id => splitGroup par.topWeights (grp id) := by
    intro xs
    induction xs with
    | nil => intro st; rfl
    | cons id xs ih =>
      intro st
      simp only [List.flatMap_cons]
      cases hemp : (grp id).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsplit_one (grp id) st, ih ⟨(grp id).length, (grp id).length⟩]
      · simp only [↓reduceIte, List.nil_append, List.isEmpty_iff.mp hemp, splitGroup, splitGroupGo]
        exact ih st
  exact hsplit_all (List.range (2 ^ par.bSub)) ⟨0, 0⟩


/-- Preservation of `domPairCount`, `BentleyInv`, and `totalPot` across one `bentleyPass`. -/
private lemma bentleyPass_step_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ t : ℕ)
    (ht : t < R) (hbSub : 4 ^ (t + 1) ≤ 2 ^ par.bSub)
    (hshift : 0 ≤ par.coordShift ∧ par.coordShift.toNat < 2 ^ par.bCoord)
    (pts : List DomPoint) (hinv : BentleyInv par R A D₀ t pts) :
    domPairCount par.topWeights P (bentleyPass par pts) = domPairCount par.topWeights P pts ∧
      BentleyInv par R A D₀ (t + 1) (bentleyPass par pts) ∧
      totalPot (4 ^ (t + 1)) (bentleyPass par pts) ≤ totalPot (4 ^ t) pts := by
  have h4t_le : 4 ^ t ≤ 2 ^ par.bSub :=
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ t)).trans hbSub
  have hsub_b : ∀ p ∈ pts, p.subId < 2 ^ par.bSub := fun p hp =>
    (hinv.hsub p hp).trans_le h4t_le
  have hc0 : ∀ p ∈ pts, 0 ≤ p.coords.headD 0 + par.coordShift := fun p hp => by
    cases hpc : p.coords with
    | nil => simp only [List.headD_nil, zero_add]; exact hshift.1
    | cons a _ => exact (hinv.hcoord p hp a (hpc ▸ List.mem_cons_self ..)).1
  have hc : ∀ p ∈ pts, (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord := fun p hp => by
    cases hpc : p.coords with
    | nil => simp only [List.headD_nil, zero_add]; exact hshift.2
    | cons a _ => exact (hinv.hcoord p hp a (hpc ▸ List.mem_cons_self ..)).2
  let grp (id : ℕ) : List DomPoint := sortGroup par (pts.filter fun p => p.subId == id)
  have hpass := bentleyPass_eq_flatMap_splitGroup par pts hsub_b hc
  have hgrp_nil_of_ge {id : ℕ} (hge : 4 ^ t ≤ id) : grp id = [] := by
    have hf : (pts.filter fun p => p.subId == id) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by
        have := hinv.hsub p hp; simp only [beq_iff_eq]; omega
    unfold grp sortGroup; rw [hf]
    exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  have hpass_4t : bentleyPass par pts =
      (List.range (4 ^ t)).flatMap fun id => splitGroup par.topWeights (grp id) := by
    rw [hpass]
    have hsplit_r : List.range (2 ^ par.bSub) =
        List.range (4 ^ t) ++ (List.range (2 ^ par.bSub - 4 ^ t)).map (· + 4 ^ t) := by
      conv_lhs => rw [show 2 ^ par.bSub = 4 ^ t + (2 ^ par.bSub - 4 ^ t) by omega, List.range_add]
      congr 1; exact List.map_congr_left fun k _ => by omega
    rw [hsplit_r, List.flatMap_append]
    have hrest : (((List.range (2 ^ par.bSub - 4 ^ t)).map (· + 4 ^ t)).flatMap
        fun id => splitGroup par.topWeights (grp id)) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun id hid => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hid
      rw [hgrp_nil_of_ge (by omega)]; rfl
    rw [hrest, List.append_nil]
  have hgrp_perm (id : ℕ) : (grp id).Perm (pts.filter fun p => p.subId == id) :=
    perm_sortGroup par _ fun p hp => hc p (List.mem_filter.mp hp).1
  have hgrp_id (id : ℕ) : ∀ p ∈ grp id, p.subId = id := fun p hp =>
    beq_iff_eq.mp (List.mem_filter.mp ((hgrp_perm id).subset hp)).2
  have hgrp_mem (id : ℕ) : ∀ p ∈ grp id, p ∈ pts := fun p hp =>
    (List.mem_filter.mp ((hgrp_perm id).subset hp)).1
  have hsg_mem_id (id : ℕ) : ∀ p ∈ splitGroup par.topWeights (grp id),
      4 * id ≤ p.subId ∧ p.subId < 4 * id + 4 := by
    have hgo : ∀ (pos : ℕ) (xs : List DomPoint), (∀ q ∈ xs, q.subId = id) →
        ∀ p ∈ splitGroupGo par.topWeights (grp id).length pos xs,
          4 * id ≤ p.subId ∧ p.subId < 4 * id + 4 := by
      intro pos xs hxs p hp
      induction xs generalizing pos with
      | nil => simp [splitGroupGo] at hp
      | cons q xs ih =>
        rw [splitGroupGo, List.mem_append] at hp
        rcases hp with h1 | h2
        · have hqid := hxs q (List.mem_cons_self ..)
          dsimp only [splitEmit] at h1
          cases hqc : q.coords with
          | nil =>
            rw [hqc] at h1; simp only [List.mem_singleton] at h1
            rw [h1]; dsimp only; rw [hqid]; omega
          | cons a rest =>
            rw [hqc] at h1
            split_ifs at h1 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            all_goals (rcases h1 with rfl | rfl <;> (dsimp only; rw [hqid]; omega))
        · exact ih (pos + 1) (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) h2
    exact hgo 0 (grp id) (hgrp_id id)
  have hpts_perm : pts.Perm ((List.range (4 ^ t)).flatMap grp) := by
    have h1 : ((List.range (4 ^ t)).flatMap grp).Perm
        ((List.range (4 ^ t)).flatMap fun id => pts.filter fun p => p.subId == id) := by
      have hfm : ∀ xs : List ℕ, (xs.flatMap grp).Perm
          (xs.flatMap fun id => pts.filter fun p => p.subId == id) := by
        intro xs; induction xs with
        | nil => exact List.Perm.refl _
        | cons id xs ih => simp only [List.flatMap_cons]; exact (hgrp_perm id).append ih
      exact hfm (List.range (4 ^ t))
    refine List.Perm.symm (h1.trans ?_)
    have hgen : ∀ (l : List DomPoint), (∀ p ∈ l, p.subId < 4 ^ t) →
        ((List.range (4 ^ t)).flatMap fun id => l.filter fun p => p.subId == id).Perm l := by
      intro l hl
      induction l with
      | nil =>
        have : ((List.range (4 ^ t)).flatMap fun id => ([] : List DomPoint)) = [] :=
          List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
        simp [this]
      | cons a l ih =>
        have ha : a.subId < 4 ^ t := hl a (List.mem_cons_self ..)
        have hstep : ∀ xs : List ℕ, xs.Nodup → a.subId ∈ xs →
            (xs.flatMap fun id => (a :: l).filter fun p => p.subId == id).Perm
              (a :: (xs.flatMap fun id => l.filter fun p => p.subId == id)) := by
          intro xs hnd hmem
          induction xs with
          | nil => cases hmem
          | cons x xs ihx =>
            rw [List.nodup_cons] at hnd
            rw [List.flatMap_cons, List.flatMap_cons, List.filter_cons]
            by_cases hax : a.subId = x
            · subst hax
              have hrest : (xs.flatMap fun id => (a :: l).filter fun p => p.subId == id) =
                  (xs.flatMap fun id => l.filter fun p => p.subId == id) := by
                refine List.flatMap_congr fun y hy => ?_
                have hne : a.subId ≠ y := fun h => hnd.1 (h ▸ hy)
                simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hne,
                  Bool.false_eq_true, ↓reduceIte]
              simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, hrest]
              exact List.Perm.refl _
            · have hmem' : a.subId ∈ xs := (List.mem_cons.mp hmem).resolve_left hax
              simp only [beq_eq_false_iff_ne.mpr hax, Bool.false_eq_true, ↓reduceIte]
              exact ((List.Perm.append_left _ (ihx hnd.2 hmem')).trans List.perm_middle)
        exact (hstep (List.range (4 ^ t)) List.nodup_range (List.mem_range.mpr ha)).trans
          (List.Perm.cons a (ih fun p hp => hl p (List.mem_cons_of_mem _ hp)))
    exact hgen pts hinv.hsub
  -- 1. Exactness of `domPairCount`!
  have hcount_eq : domPairCount par.topWeights P (bentleyPass par pts) =
      domPairCount par.topWeights P pts := by
    rw [hpass_4t, domPairCount_perm par.topWeights P hpts_perm]
    rw [domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t))
          (fun id => splitGroup par.topWeights (grp id))
          (fun i j hi hj hne p hp q hq => by
            have hi' := hsg_mem_id (List.range (4 ^ t))[i] p hp
            have hj' := hsg_mem_id (List.range (4 ^ t))[j] q hq
            simp only [List.getElem_range] at hi' hj'; omega),
        domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t)) grp
          (fun i j hi hj hne p hp q hq => by
            rw [hgrp_id _ p hp, hgrp_id _ q hq]
            simp only [List.getElem_range]; exact hne)]
    refine congrArg List.sum (List.map_congr_left fun id _ => ?_)
    cases hge : grp id with
    | nil => simp [splitGroup, splitGroupGo, domPairCount]
    | cons p₀ rest =>
      have hp₀ : p₀ ∈ grp id := hge ▸ List.mem_cons_self ..
      have hdim : ∀ p ∈ grp id, p.coords.length = p₀.coords.length := fun p hp =>
        hinv.hunif p (hgrp_mem id p hp) p₀ (hgrp_mem id p₀ hp₀)
          ((hgrp_id id p hp).trans (hgrp_id id p₀ hp₀).symm)
      have hsort := sortGroup_sorted par (pts.filter fun p => p.subId == id)
        (fun p hp => hc0 p (List.mem_filter.mp hp).1) (fun p hp => hc p (List.mem_filter.mp hp).1)
      rw [← hge]
      exact domPairCount_splitGroup_eq par.topWeights P par id p₀.coords.length (grp id)
        (hgrp_id id) hdim hsort
  -- 2 & 3. Child characterization for every `id < 4 ^ t` and `c ∈ {0, 1, 2, 3}`.
  have hfilter_pass (id : ℕ) (hid : id < 4 ^ t) (c : ℕ) (hc4 : c < 4) :
      ((bentleyPass par pts).filter fun p => p.subId == 4 * id + c) =
        (splitGroup par.topWeights (grp id)).filter fun p => p.subId == 4 * id + c := by
    rw [hpass_4t, List.filter_flatMap]
    have hstep : ((List.range (4 ^ t)).flatMap fun k =>
          (splitGroup par.topWeights (grp k)).filter fun p => p.subId == 4 * id + c) =
        (List.range (4 ^ t)).flatMap fun k =>
          if k = id then (splitGroup par.topWeights (grp k)).filter fun p => p.subId == 4 * id + c
          else [] := by
      refine List.flatMap_congr fun k _ => ?_
      by_cases hki : k = id
      · simp only [hki, ↓reduceIte]
      · simp only [hki, ↓reduceIte]
        refine List.filter_eq_nil_iff.mpr fun p hp => ?_
        have hb := hsg_mem_id k p hp
        simp only [beq_iff_eq]; omega
    rw [hstep]
    have huniq := list_range_filter_unique hid (fun k => decide (k = id))
      (by simp) (fun j _ hne => by simp [hne])
    have hfm : ∀ xs : List ℕ,
        (xs.flatMap fun k => if k = id then
            (splitGroup par.topWeights (grp k)).filter fun p => p.subId == 4 * id + c else []) =
        (xs.filter fun k => decide (k = id)).flatMap fun k =>
          (splitGroup par.topWeights (grp k)).filter fun p => p.subId == 4 * id + c := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.filter_cons]
        by_cases hx : x = id
        · simp only [hx, ↓reduceIte, decide_true, List.flatMap_cons, ih]
        · simp only [hx, ↓reduceIte, decide_false, Bool.false_eq_true, List.nil_append, ih]
    rw [hfm, huniq, List.flatMap_singleton]
  have hpot_of_perm {Gc Cc : List DomPoint} {dc : ℕ} (hp : Gc.Perm Cc)
      (hd : ∀ p ∈ Cc, p.coords.length = dc) :
      groupPot Gc = Cc.length * potFactor (Nat.clog 2 Cc.length) dc := by
    unfold groupPot
    rw [hp.length_eq]
    cases hGc : Gc with
    | nil =>
      have hlen0 : Cc.length = 0 := by rw [← hp.length_eq, hGc]; rfl
      rw [hlen0, zero_mul, zero_mul]
    | cons q rest =>
      have hq : q ∈ Cc := hp.subset (hGc ▸ List.mem_cons_self ..)
      simp only [List.headD_cons, hd q hq]
  have hgroup_props (id : ℕ) (hid : id < 4 ^ t) :
      let G := grp id
      let SG := splitGroup par.topWeights G
      (∀ p ∈ SG, p.coords.length ≤ D₀) ∧
      (∀ p ∈ SG, ∀ a ∈ p.coords,
        0 ≤ a + par.coordShift ∧ (a + par.coordShift).toNat < 2 ^ par.bCoord) ∧
      (∀ p ∈ SG,
        p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A) ∧
      (∀ c < 4, let Gc := SG.filter fun p => p.subId == 4 * id + c
        (∀ p ∈ Gc, ∀ q ∈ Gc, p.coords.length = q.coords.length) ∧
        (∀ p ∈ Gc, p.coords.length = 0 ∨ Nat.clog 2 Gc.length + p.coords.length ≤ R - (t + 1))) ∧
      groupPot (SG.filter fun p => p.subId == 4 * id) +
        groupPot (SG.filter fun p => p.subId == 4 * id + 1) +
        groupPot (SG.filter fun p => p.subId == 4 * id + 2) +
        groupPot (SG.filter fun p => p.subId == 4 * id + 3) ≤ groupPot G := by
    intro G SG
    have hG_mem : ∀ p ∈ G, p ∈ pts := hgrp_mem id
    have hG_id : ∀ p ∈ G, p.subId = id := hgrp_id id
    have hG_len_eq : G.length = (pts.filter fun p => p.subId == id).length :=
      (hgrp_perm id).length_eq
    cases hG_nil : G with
    | nil =>
      have hSG : SG = [] := by dsimp only [SG]; rw [hG_nil]; rfl
      simp only [hSG, List.not_mem_nil, false_implies, implies_true, List.filter_nil, groupPot,
        List.length_nil, zero_mul, add_zero, le_refl, and_self]
    | cons p₀ restG =>
      have hp₀_G : p₀ ∈ G := hG_nil ▸ List.mem_cons_self ..
      have hdim_all : ∀ p ∈ G, p.coords.length = p₀.coords.length := fun p hp =>
        hinv.hunif p (hG_mem p hp) p₀ (hG_mem p₀ hp₀_G) ((hG_id p hp).trans (hG_id p₀ hp₀_G).symm)
      have hbud_G : p₀.coords.length = 0 ∨ Nat.clog 2 G.length + p₀.coords.length ≤ R - t := by
        rw [hG_len_eq]
        exact hinv.hbud id hid p₀ ((hgrp_perm id).subset hp₀_G)
      cases hd0 : p₀.coords.length with
      | zero =>
        have hgo_leaf : ∀ (pos : ℕ) (xs : List DomPoint), (∀ p ∈ xs, p.coords = []) →
            splitGroupGo par.topWeights G.length pos xs =
              xs.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ := by
          intro pos xs hnil; induction xs generalizing pos with
          | nil => rfl
          | cons p xs ih =>
            have hp0 := hnil p (List.mem_cons_self ..)
            simp only [splitGroupGo, splitEmit, hp0, List.singleton_append, List.map_cons,
              ih (pos + 1) fun q hq => hnil q (List.mem_cons_of_mem _ hq)]
        have hSG_eq : SG = G.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ :=
          hgo_leaf 0 G fun p hp => List.eq_nil_of_length_eq_zero ((hdim_all p hp).trans hd0)
        have hfilt0 : SG.filter (fun p => p.subId == 4 * id) = SG :=
          List.filter_eq_self.mpr fun p hp => by
            rw [hSG_eq] at hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            simp only [hG_id q hq, beq_self_eq_true]
        have hfilt_pos (c : ℕ) (hc1 : 1 ≤ c) (hc4 : c < 4) :
            SG.filter (fun p => p.subId == 4 * id + c) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by
            rw [hSG_eq] at hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            simp only [hG_id q hq, beq_iff_eq]; omega
        refine ⟨fun p hp => ?_, fun p hp a ha => ?_, fun p hp => ?_, fun c hc4 => ?_, ?_⟩
        · rw [hSG_eq] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact Nat.zero_le _
        · rw [hSG_eq] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; cases ha
        · rw [hSG_eq] at hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hq0 : q.coords.length = 0 := (hdim_all q hq).trans hd0
          simpa only [hq0, List.length_nil] using hinv.hacc q (hG_mem q hq)
        · rcases Nat.eq_zero_or_pos c with rfl | hc1
          · rw [Nat.add_zero, hfilt0]
            refine ⟨fun p hp q hq => ?_, fun p hp => ?_⟩
            · rw [hSG_eq] at hp hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; rfl
            · rw [hSG_eq] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
              exact Or.inl rfl
          · rw [hfilt_pos c hc1 hc4]; simp
        · rw [hfilt0, hfilt_pos 1 (by omega) (by omega), hfilt_pos 2 (by omega) (by omega),
            hfilt_pos 3 (by omega) (by omega)]
          unfold groupPot
          rw [hSG_eq, List.length_map, List.length_nil, zero_mul, add_zero, add_zero, add_zero,
            hG_nil]
          simp only [List.map_cons, List.headD_cons, hd0, List.length_nil, le_refl]
      | succ d' =>
        have hbud_nz : Nat.clog 2 G.length + (d' + 1) ≤ R - t := by
          rw [hd0] at hbud_G
          rcases hbud_G with h0 | hle
          · simp at h0
          · exact hle
        by_cases hlen1 : G.length ≤ 1
        · have hgo_nil : ∀ (pos : ℕ) (xs : List DomPoint),
              (∀ p ∈ xs, p.coords.length = d' + 1) →
              splitGroupGo par.topWeights G.length pos xs = [] := by
            intro pos xs hxs; induction xs generalizing pos with
            | nil => rfl
            | cons p xs ih =>
              have hp := hxs p (List.mem_cons_self ..)
              cases hpc : p.coords with
              | nil => rw [hpc] at hp; simp at hp
              | cons a rest =>
                simp only [splitGroupGo, splitEmit, hpc, hlen1, ↓reduceIte, List.nil_append]
                exact ih (pos + 1) fun q hq => hxs q (List.mem_cons_of_mem _ hq)
          have hSG : SG = [] := hgo_nil 0 G fun p hp => (hdim_all p hp).trans hd0
          simp only [hSG, List.not_mem_nil, false_implies, implies_true, List.filter_nil, groupPot,
            List.length_nil, zero_mul, add_zero, Nat.zero_le, and_self]
        · have hm2 : 2 ≤ G.length := by omega
          set mid := G.length / 2
          let L := G.take mid
          let R_l := G.drop mid
          have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
          have hRlen : R_l.length = G.length - mid := List.length_drop
          let wj : ℤ := par.topWeights.getD d' 0
          let C0 : List DomPoint := L.map fun p => ⟨4 * p.subId, p.isRed, p.coords, p.acc⟩
          let C1 : List DomPoint := R_l.map fun p => ⟨4 * p.subId + 1, p.isRed, p.coords, p.acc⟩
          let C2 : List DomPoint :=
            (L.filter fun p => !p.isRed).map
              (fun p => ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩) ++
            (R_l.filter fun p => p.isRed).map
              (fun p => ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + wj⟩)
          let C3 : List DomPoint :=
            (L.filter fun p => p.isRed).map
              (fun p => ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩) ++
            (R_l.filter fun p => !p.isRed).map
              (fun p => ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩)
          have hG_d : ∀ p ∈ G, p.coords.length = d' + 1 := fun p hp => (hdim_all p hp).trans hd0
          have hperm_SG : SG.Perm (C0 ++ C1 ++ C2 ++ C3) :=
            perm_splitGroup_children par.topWeights d' G hm2 hG_d
          have hC0_id : ∀ p ∈ C0, p.subId = 4 * id := fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            dsimp only; rw [hG_id q (List.mem_of_mem_take hq)]
          have hC1_id : ∀ p ∈ C1, p.subId = 4 * id + 1 := fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            dsimp only; rw [hG_id q (List.mem_of_mem_drop hq)]
          have hC2_id : ∀ p ∈ C2, p.subId = 4 * id + 2 :=
            splitCross_mem_subId hG_id (fun _ => rfl) (fun _ => rfl)
          have hC3_id : ∀ p ∈ C3, p.subId = 4 * id + 3 :=
            splitCross_mem_subId hG_id (fun _ => rfl) (fun _ => rfl)
          have hC0_d : ∀ p ∈ C0, p.coords.length = d' + 1 := fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hG_d q (List.mem_of_mem_take hq)
          have hC1_d : ∀ p ∈ C1, p.coords.length = d' + 1 := fun p hp => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hG_d q (List.mem_of_mem_drop hq)
          have hC2_d : ∀ p ∈ C2, p.coords.length = d' :=
            splitCross_mem_length hG_d (fun _ => rfl) (fun _ => rfl)
          have hC3_d : ∀ p ∈ C3, p.coords.length = d' :=
            splitCross_mem_length hG_d (fun _ => rfl) (fun _ => rfl)
          have hfilt_eq (c : ℕ) (Cc : List DomPoint) (hCc : ∀ p ∈ Cc, p.subId = 4 * id + c) :
              Cc.filter (fun p => p.subId == 4 * id + c) = Cc :=
            List.filter_eq_self.mpr fun p hp => beq_iff_eq.mpr (hCc p hp)
          have hfilt_nil {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) (Cc : List DomPoint)
              (hCc : ∀ p ∈ Cc, p.subId = 4 * id + c₁) :
              Cc.filter (fun p => p.subId == 4 * id + c₂) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              rw [hCc p hp]; simp only [beq_iff_eq]; omega
          have hP0 : (SG.filter fun p => p.subId == 4 * id).Perm C0 := by
            have h1 := hperm_SG.filter (fun p => p.subId == 4 * id)
            simp only [List.filter_append] at h1
            have h00 := hfilt_eq 0 C0 (by simpa only [Nat.add_zero] using hC0_id)
            have h10 := hfilt_nil (by omega : 1 ≠ 0) C1 hC1_id
            have h20 := hfilt_nil (by omega : 2 ≠ 0) C2 hC2_id
            have h30 := hfilt_nil (by omega : 3 ≠ 0) C3 hC3_id
            simp only [Nat.add_zero] at h00 h10 h20 h30
            rw [h00, h10, h20, h30, List.append_nil, List.append_nil, List.append_nil] at h1
            exact h1
          have hP1 : (SG.filter fun p => p.subId == 4 * id + 1).Perm C1 := by
            have h1 := hperm_SG.filter (fun p => p.subId == 4 * id + 1)
            simp only [List.filter_append] at h1
            rw [hfilt_nil (by omega : 0 ≠ 1) C0 (by simpa using hC0_id),
                hfilt_eq 1 C1 hC1_id,
                hfilt_nil (by omega : 2 ≠ 1) C2 hC2_id,
                hfilt_nil (by omega : 3 ≠ 1) C3 hC3_id,
                List.nil_append, List.append_nil, List.append_nil] at h1
            exact h1
          have hP2 : (SG.filter fun p => p.subId == 4 * id + 2).Perm C2 := by
            have h1 := hperm_SG.filter (fun p => p.subId == 4 * id + 2)
            simp only [List.filter_append] at h1
            rw [hfilt_nil (by omega : 0 ≠ 2) C0 (by simpa using hC0_id),
                hfilt_nil (by omega : 1 ≠ 2) C1 hC1_id,
                hfilt_eq 2 C2 hC2_id,
                hfilt_nil (by omega : 3 ≠ 2) C3 hC3_id,
                List.nil_append, List.nil_append, List.append_nil] at h1
            exact h1
          have hP3 : (SG.filter fun p => p.subId == 4 * id + 3).Perm C3 := by
            have h1 := hperm_SG.filter (fun p => p.subId == 4 * id + 3)
            simp only [List.filter_append] at h1
            rw [hfilt_nil (by omega : 0 ≠ 3) C0 (by simpa using hC0_id),
                hfilt_nil (by omega : 1 ≠ 3) C1 hC1_id,
                hfilt_nil (by omega : 2 ≠ 3) C2 hC2_id,
                hfilt_eq 3 C3 hC3_id,
                List.nil_append, List.nil_append, List.nil_append] at h1
            exact h1
          have hclog := clog_half_le hm2
          have hk1 : 1 ≤ Nat.clog 2 G.length := by
            have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < G.length); omega
          have hC0_len : C0.length = mid := by simp [C0, hLlen]
          have hC1_len : C1.length = G.length - mid := by simp [C1, hRlen]
          have hC23_len : C2.length + C3.length = G.length := by
            have hsum_rb : ∀ xs : List DomPoint,
                (xs.filter fun p => !p.isRed).length + (xs.filter fun p => p.isRed).length =
                  xs.length := by
              intro xs; induction xs with
              | nil => simp
              | cons p t ih =>
                rw [List.filter_cons, List.filter_cons, List.length_cons]
                cases p.isRed <;>
                  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    List.length_cons] <;> omega
            have hLsum := hsum_rb L
            have hRsum := hsum_rb R_l
            simp only [C2, C3, List.length_append, List.length_map]; omega
          have hpot_calc :
              C0.length * potFactor (Nat.clog 2 C0.length) (d' + 1) +
              C1.length * potFactor (Nat.clog 2 C1.length) (d' + 1) +
              C2.length * potFactor (Nat.clog 2 C2.length) d' +
              C3.length * potFactor (Nat.clog 2 C3.length) d' ≤
              G.length * potFactor (Nat.clog 2 G.length) (d' + 1) := by
            set k := Nat.clog 2 G.length
            have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
            have h0 : C0.length * potFactor (Nat.clog 2 C0.length) (d' + 1) ≤
                C0.length * potFactor (k - 1) (d' + 1) :=
              groupPot_mono_k (hC0_len ▸ hclog.1)
            have h1 : C1.length * potFactor (Nat.clog 2 C1.length) (d' + 1) ≤
                C1.length * potFactor (k - 1) (d' + 1) :=
              groupPot_mono_k (hC1_len ▸ hclog.2)
            have h2 : C2.length * potFactor (Nat.clog 2 C2.length) d' ≤
                C2.length * potFactor k d' :=
              groupPot_mono_k (Nat.clog_mono_right 2 (by omega : C2.length ≤ G.length))
            have h3 : C3.length * potFactor (Nat.clog 2 C3.length) d' ≤
                C3.length * potFactor k d' :=
              groupPot_mono_k (Nat.clog_mono_right 2 (by omega : C3.length ≤ G.length))
            have hpas : potFactor (k - 1) (d' + 1) + potFactor k d' ≤ potFactor k (d' + 1) := by
              have hp := potFactor_pascal (k - 1) d'
              rw [← hk_eq] at hp; omega
            calc _ ≤ (C0.length + C1.length) * potFactor (k - 1) (d' + 1) +
                    (C2.length + C3.length) * potFactor k d' := by
                  rw [Nat.add_mul, Nat.add_mul]; omega
              _ = G.length * (potFactor (k - 1) (d' + 1) + potFactor k d') := by
                  rw [hC0_len, hC1_len, Nat.add_sub_of_le (Nat.div_le_self _ _), hC23_len,
                    Nat.mul_add]
              _ ≤ G.length * potFactor k (d' + 1) := Nat.mul_le_mul_left G.length hpas
          have hSG_mem_cases (p : DomPoint) (hp : p ∈ SG) :
              p ∈ C0 ∨ p ∈ C1 ∨ p ∈ C2 ∨ p ∈ C3 := by
            have h1 := hperm_SG.subset hp
            simp only [List.mem_append, or_assoc] at h1
            exact h1
          have hd'_le_D0 : d' + 1 ≤ D₀ := hd0 ▸ hinv.hlen p₀ (hG_mem p₀ hp₀_G)
          refine ⟨fun p hp => ?_, fun p hp a ha => ?_, fun p hp => ?_, fun c hc4 => ?_, ?_⟩
          · rcases hSG_mem_cases p hp with h | h | h | h
            · rw [hC0_d p h]; exact hd'_le_D0
            · rw [hC1_d p h]; exact hd'_le_D0
            · rw [hC2_d p h]; omega
            · rw [hC3_d p h]; omega
          · rcases hSG_mem_cases p hp with h | h | h | h
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              exact hinv.hcoord q (hG_mem q (List.mem_of_mem_take hq)) a ha
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              exact hinv.hcoord q (hG_mem q (List.mem_of_mem_drop hq)) a ha
            · rcases List.mem_append.mp h with h1 | h1 <;>
                · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
                  have hqG : q ∈ G := by
                    first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
                          | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1
                  exact hinv.hcoord q (hG_mem q hqG) a (List.mem_of_mem_tail ha)
            · rcases List.mem_append.mp h with h1 | h1 <;>
                · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
                  have hqG : q ∈ G := by
                    first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
                          | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1
                  exact hinv.hcoord q (hG_mem q hqG) a (List.mem_of_mem_tail ha)
          · rcases hSG_mem_cases p hp with h | h | h | h
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              exact hinv.hacc q (hG_mem q (List.mem_of_mem_take hq))
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              exact hinv.hacc q (hG_mem q (List.mem_of_mem_drop hq))
            · rcases List.mem_append.mp h with h1 | h1
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
                have hqG : q ∈ G := List.mem_of_mem_take (List.mem_filter.mp hq).1
                have hqd := hG_d q hqG
                have haccq := hinv.hacc q (hG_mem q hqG)
                have htl : q.coords.tail.length = d' := by simp [hqd]
                rw [hqd] at haccq; dsimp only; rw [htl]
                exact (Nat.add_le_add_left (sum_natAbs_take_le par.topWeights d') _).trans haccq
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
                have hqG : q ∈ G := List.mem_of_mem_drop (List.mem_filter.mp hq).1
                have hqd := hG_d q hqG
                have haccq := hinv.hacc q (hG_mem q hqG)
                have htl : q.coords.tail.length = d' := by simp [hqd]
                rw [hqd, sum_natAbs_take_succ] at haccq
                dsimp only; rw [htl]
                have htri := Int.natAbs_add_le q.acc wj
                dsimp only [wj] at htri
                omega
            · rcases List.mem_append.mp h with h1 | h1 <;>
                · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
                  have hqG : q ∈ G := by
                    first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
                          | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1
                  have hqd := hG_d q hqG
                  have haccq := hinv.hacc q (hG_mem q hqG)
                  have htl : q.coords.tail.length = d' := by simp [hqd]
                  rw [hqd] at haccq; dsimp only; rw [htl]
                  exact (Nat.add_le_add_left (sum_natAbs_take_le par.topWeights d') _).trans haccq
          · have hcase (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) :
                let Gc := SG.filter fun p => p.subId == 4 * id + c
                (∀ p ∈ Gc, ∀ q ∈ Gc, p.coords.length = q.coords.length) ∧
                (∀ p ∈ Gc, p.coords.length = 0 ∨
                  Nat.clog 2 Gc.length + p.coords.length ≤ R - (t + 1)) := by
              rcases hc with rfl | rfl | rfl | rfl
              · simp only [Nat.add_zero]
                refine ⟨fun p hp q hq =>
                  (hC0_d p (hP0.subset hp)).trans (hC0_d q (hP0.subset hq)).symm,
                  fun p hp => Or.inr ?_⟩
                rw [hP0.length_eq, hC0_d p (hP0.subset hp), hC0_len]
                have h1 := hclog.1; dsimp only [mid] at *; omega
              · refine ⟨fun p hp q hq =>
                  (hC1_d p (hP1.subset hp)).trans (hC1_d q (hP1.subset hq)).symm,
                  fun p hp => Or.inr ?_⟩
                rw [hP1.length_eq, hC1_d p (hP1.subset hp), hC1_len]
                have h2 := hclog.2; dsimp only [mid] at *; omega
              · refine ⟨fun p hp q hq =>
                  (hC2_d p (hP2.subset hp)).trans (hC2_d q (hP2.subset hq)).symm,
                  fun p hp => Or.inr ?_⟩
                rw [hP2.length_eq, hC2_d p (hP2.subset hp)]
                have hcl : Nat.clog 2 C2.length ≤ Nat.clog 2 G.length :=
                  Nat.clog_mono_right 2 (by omega)
                omega
              · refine ⟨fun p hp q hq =>
                  (hC3_d p (hP3.subset hp)).trans (hC3_d q (hP3.subset hq)).symm,
                  fun p hp => Or.inr ?_⟩
                rw [hP3.length_eq, hC3_d p (hP3.subset hp)]
                have hcl : Nat.clog 2 C3.length ≤ Nat.clog 2 G.length :=
                  Nat.clog_mono_right 2 (by omega)
                omega
            exact hcase (by omega)
          · rw [hpot_of_perm hP0 hC0_d, hpot_of_perm hP1 hC1_d,
                hpot_of_perm hP2 hC2_d, hpot_of_perm hP3 hC3_d]
            have hG_pot : groupPot (p₀ :: restG) =
                G.length * potFactor (Nat.clog 2 G.length) (d' + 1) := by
              unfold groupPot; rw [hG_nil]; simp only [List.headD_cons, hd0]
            rw [hG_pot]
            exact hpot_calc
  -- Assemble `BentleyInv` at `t + 1` and `totalPot` monotonicity.
  have hinv_next : BentleyInv par R A D₀ (t + 1) (bentleyPass par pts) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hpass_4t] at hp
      obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp hp
      have hid_lt : id < 4 ^ t := List.mem_range.mp hid
      have hb := hsg_mem_id id p hpsg
      rw [pow_succ]; omega
    · intro p hp
      rw [hpass_4t] at hp
      obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp hp
      exact (hgroup_props id (List.mem_range.mp hid)).1 p hpsg
    · intro p hp a ha
      rw [hpass_4t] at hp
      obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp hp
      exact (hgroup_props id (List.mem_range.mp hid)).2.1 p hpsg a ha
    · intro p hp
      rw [hpass_4t] at hp
      obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp hp
      exact (hgroup_props id (List.mem_range.mp hid)).2.2.1 p hpsg
    · intro p hp q hq heq
      rw [hpass_4t] at hp
      obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp hp
      have hid_lt : id < 4 ^ t := List.mem_range.mp hid
      have hpid := hsg_mem_id id p hpsg
      set c := p.subId - 4 * id
      have hc4 : c < 4 := by omega
      have hpid_eq : p.subId = 4 * id + c := by omega
      have hfilt := hfilter_pass id hid_lt c hc4
      have hp' : p ∈ (splitGroup par.topWeights (grp id)).filter fun r => r.subId == 4 * id + c :=
        by
        rw [← hfilt]; exact List.mem_filter.mpr ⟨by rw [hpass_4t]; exact List.mem_flatMap.mpr ⟨id,
          hid, hpsg⟩,
          beq_iff_eq.mpr hpid_eq⟩
      have hq' : q ∈ (splitGroup par.topWeights (grp id)).filter fun r => r.subId == 4 * id + c :=
        by
        rw [← hfilt]; exact List.mem_filter.mpr ⟨hq, beq_iff_eq.mpr (heq.symm.trans hpid_eq)⟩
      obtain ⟨_, _, _, hchildren, _⟩ := hgroup_props id hid_lt
      exact (hchildren c hc4).1 p hp' q hq'
    · intro id' hid' G' p hp
      have hdiv_lt : id' / 4 < 4 ^ t := by rw [pow_succ] at hid'; omega
      have hmod_lt : id' % 4 < 4 := Nat.mod_lt _ (by decide)
      have hdecomp : 4 * (id' / 4) + id' % 4 = id' := Nat.div_add_mod id' 4
      have hfilt := hfilter_pass (id' / 4) hdiv_lt (id' % 4) hmod_lt
      rw [hdecomp] at hfilt
      have hp' : p ∈ (splitGroup par.topWeights (grp (id' / 4))).filter
          fun r => r.subId == 4 * (id' / 4) + id' % 4 := by
        rw [hdecomp, ← hfilt]; exact hp
      obtain ⟨_, _, _, hchildren, _⟩ := hgroup_props (id' / 4) hdiv_lt
      have hres := (hchildren (id' % 4) hmod_lt).2 p hp'
      rwa [hdecomp, ← hfilt] at hres
  have hpot_next : totalPot (4 ^ (t + 1)) (bentleyPass par pts) ≤ totalPot (4 ^ t) pts := by
    have hrange4 : ∀ N : ℕ, List.range (N * 4) =
        (List.range N).flatMap fun id => [4 * id, 4 * id + 1, 4 * id + 2, 4 * id + 3] := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.succ_mul, List.range_add, ih]
        conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have h4 : List.range 4 = [0, 1, 2, 3] := rfl
        rw [h4]; simp only [List.map_cons, List.map_nil]
        congr 1; ring_nf
    unfold totalPot
    rw [pow_succ, hrange4, List.map_flatMap]
    have hsum_flatMap : ∀ (xs : List ℕ) (f : ℕ → List ℕ),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro xs f; induction xs with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    rw [hsum_flatMap]
    have hle_list : ∀ (xs : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ xs, f x ≤ g x) →
        (xs.map f).sum ≤ (xs.map g).sum := by
      intro xs f g hfg; induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hfg x (List.mem_cons_self ..))
          (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
    refine hle_list (List.range (4 ^ t)) _ _ fun id hid => ?_
    have hid_lt : id < 4 ^ t := List.mem_range.mp hid
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show 4 * id = 4 * id + 0 by omega, hfilter_pass id hid_lt 0 (by decide),
        hfilter_pass id hid_lt 1 (by decide), hfilter_pass id hid_lt 2 (by decide),
        hfilter_pass id hid_lt 3 (by decide), Nat.add_zero]
    have hgrp_pot_eq : groupPot (grp id) = groupPot (pts.filter fun p => p.subId == id) := by
      cases hg : pts.filter fun p => p.subId == id with
      | nil =>
        have h1 := hgrp_perm id
        rw [hg] at h1
        rw [h1.eq_nil]
      | cons q rest =>
        have hq_mem : q ∈ pts.filter fun p => p.subId == id := hg ▸ List.mem_cons_self ..
        have hdim_f : ∀ p ∈ pts.filter fun p => p.subId == id, p.coords.length = q.coords.length :=
          fun p hp => hinv.hunif p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq_mem).1
            ((beq_iff_eq.mp (List.mem_filter.mp hp).2).trans
              (beq_iff_eq.mp (List.mem_filter.mp hq_mem).2).symm)
        rw [hpot_of_perm (hgrp_perm id) hdim_f]
        unfold groupPot
        rw [hg]; simp only [List.headD_cons]
    have h4 := (hgroup_props id hid_lt).2.2.2.2
    rw [← hgrp_pot_eq]
    omega
  exact ⟨hcount_eq, hinv_next, hpot_next⟩

/-- Multi-round Bentley dominance invariant across all `t ≤ R` iterations. -/
lemma bentleyPass_iterate_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ : ℕ)
    (hbSub : 4 ^ R ≤ 2 ^ par.bSub)
    (hshift : 0 ≤ par.coordShift ∧ par.coordShift.toNat < 2 ^ par.bCoord)
    (pts : List DomPoint) (hinv0 : BentleyInv par R A D₀ 0 pts) :
    ∀ t ≤ R,
      domPairCount par.topWeights P ((bentleyPass par)^[t] pts) =
        domPairCount par.topWeights P pts ∧
      BentleyInv par R A D₀ t ((bentleyPass par)^[t] pts) ∧
      totalPot (4 ^ t) ((bentleyPass par)^[t] pts) ≤ totalPot 1 pts := by
  intro t ht
  induction t with
  | zero => exact ⟨rfl, hinv0, le_rfl⟩
  | succ t ih =>
    obtain ⟨hc, hi, hp⟩ := ih (by omega)
    have h4t : 4 ^ (t + 1) ≤ 2 ^ par.bSub :=
      (Nat.pow_le_pow_right (by omega) ht).trans hbSub
    obtain ⟨hc', hi', hp'⟩ := bentleyPass_step_spec par P R A D₀ t (by omega) h4t hshift _ hi
    rw [Function.iterate_succ_apply']
    exact ⟨hc'.trans hc, hi', hp'.trans hp⟩


/-! #### Leaf Tally Correctness & Initial Split Equivalence -/

/-- Exact number of ordered `(r, b)` index pairs `i < j` with `r` red and `b` blue in `G`. -/
private def redBeforeBlueCount : List DomPoint → ℕ
  | [] => 0
  | p :: xs => (if p.isRed then (xs.filter fun q => !q.isRed).length else 0) + redBeforeBlueCount xs

private lemma foldl_leafTallyStep_same (id seen tot : ℕ) (xs : List DomPoint)
    (hxs : ∀ p ∈ xs, p.subId = id) :
    xs.foldl leafTallyStep ⟨true, id, seen, tot⟩ =
      ⟨true, id, seen + (xs.filter fun p => p.isRed).length,
        tot + seen * (xs.filter fun p => !p.isRed).length + redBeforeBlueCount xs⟩ := by
  induction xs generalizing seen tot with
  | nil => simp [redBeforeBlueCount]
  | cons p xs ih =>
    have hp : p.subId = id := hxs p (List.mem_cons_self ..)
    have hxs' : ∀ q ∈ xs, q.subId = id := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, leafTallyStep, hp, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.filter_cons, redBeforeBlueCount]
    cases hred : p.isRed
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons, zero_add]
      rw [ih seen (tot + seen) hxs']
      congr 1; ring
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
      rw [ih (seen + 1) tot hxs']
      congr 1 <;> ring

private lemma countLeafSorted_groups (groups : List (ℕ × List DomPoint))
    (hnd : (groups.map Prod.fst).Nodup)
    (hmem : ∀ g ∈ groups, ∀ p ∈ g.2, p.subId = g.1) :
    countLeafSorted (groups.flatMap Prod.snd) =
      (groups.map fun g => redBeforeBlueCount g.2).sum := by
  have hgo : ∀ (gs : List (ℕ × List DomPoint)) (st : LeafTallyState),
      (gs.map Prod.fst).Nodup →
      (∀ g ∈ gs, ∀ p ∈ g.2, p.subId = g.1) →
      (st.hasCur = true → st.curId ∉ gs.map Prod.fst) →
      ((gs.flatMap Prod.snd).foldl leafTallyStep st).total =
        st.total + (gs.map fun g => redBeforeBlueCount g.2).sum := by
    intro gs
    induction gs with
    | nil => intro st _ _ _; simp
    | cons g gs ih =>
      intro st hndg hmemg hnot
      rw [List.map_cons, List.nodup_cons] at hndg
      simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons]
      cases hg : g.2 with
      | nil =>
        simp only [List.foldl_nil, redBeforeBlueCount, zero_add]
        exact ih st hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx))
          (fun h hm => hnot h (List.mem_cons_of_mem _ hm))
      | cons p ps =>
        have hp_id : p.subId = g.1 := hmemg g (List.mem_cons_self ..) p (hg ▸ List.mem_cons_self ..)
        have hps_id : ∀ q ∈ ps, q.subId = g.1 := fun q hq =>
          hmemg g (List.mem_cons_self ..) q (hg ▸ List.mem_cons_of_mem _ hq)
        have hreset : (st.hasCur && (p.subId == st.curId)) = false := by
          cases hhas : st.hasCur
          · rfl
          · have hne : p.subId ≠ st.curId := fun heq =>
              hnot hhas (heq ▸ hp_id ▸ List.mem_cons_self ..)
            simp [beq_eq_false_iff_ne.mpr hne]
        simp only [List.foldl_cons, leafTallyStep, redBeforeBlueCount]
        rw [hreset]
        simp only [Bool.false_eq_true, ↓reduceIte, hp_id]
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
          rw [foldl_leafTallyStep_same g.1 0 st.total ps hps_id]
          rw [ih _ hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx)) (fun _ => hndg.1)]
          dsimp only; omega
        · simp only [↓reduceIte, zero_add]
          rw [foldl_leafTallyStep_same g.1 1 st.total ps hps_id]
          rw [ih _ hndg.2 (fun x hx => hmemg x (List.mem_cons_of_mem _ hx)) (fun _ => hndg.1)]
          dsimp only; omega
  simpa only [countLeafSorted, zero_add] using
    hgo groups ⟨false, 0, 0, 0⟩ hnd hmem (fun h => by cases h)

/-- `redBeforeBlueCount` equals `domPairCount` on a single sorted leaf `subId` group whenever
red precedes blue iff `P r.acc b.acc = true`. -/
private lemma redBeforeBlueCount_eq_domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool) (id : ℕ)
    (G : List DomPoint) (hid : ∀ p ∈ G, p.subId = id) (hleaf : ∀ p ∈ G, p.coords = [])
    (hiff : ∀ i j (hi : i < G.length) (hj : j < G.length),
      G[i].isRed = true → G[j].isRed = false → (i < j ↔ P G[i].acc G[j].acc = true)) :
    redBeforeBlueCount G = domPairCount topW P G := by
  induction G with
  | nil => rfl
  | cons p xs ih =>
    have hp_id := hid p (List.mem_cons_self ..)
    have hp_leaf := hleaf p (List.mem_cons_self ..)
    have hxs_id : ∀ q ∈ xs, q.subId = id := fun q hq => hid q (List.mem_cons_of_mem _ hq)
    have hxs_leaf : ∀ q ∈ xs, q.coords = [] := fun q hq => hleaf q (List.mem_cons_of_mem _ hq)
    have hih := ih hxs_id hxs_leaf fun i j hi hj hri hbj =>
      hiff (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hri hbj |>
        (by simpa only [Nat.succ_lt_succ_iff, List.getElem_cons_succ] using ·)
    -- Unfold `domPairCount` on `p :: xs` into 4 pieces: `(p, p)`, `(p, xs)`, `(xs, p)`, `(xs, xs)`.
    unfold domPairCount at hih ⊢
    simp only [List.map_cons, List.sum_cons, redBeforeBlueCount]
    have hpp : (if domPairMatch topW P p p then 1 else 0) = 0 := by
      cases hp_r : p.isRed <;> simp [domPairMatch, hp_r]
    have hsplit_tail : ∀ (A B : List DomPoint), (A.map fun r =>
        (if domPairMatch topW P r p then 1 else 0) +
          (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum =
        (A.map fun r => if domPairMatch topW P r p then 1 else 0).sum +
          (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum := by
      intro A B; induction A with
      | nil => simp
      | cons a t iht =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, iht]; omega
    rw [hpp, zero_add, hsplit_tail xs xs, ← hih]
    -- Show `(xs, p)` contributes 0 (no `r` at index `j+1` precedes `p` at index `0`).
    have hxs_p : (xs.map fun r => if domPairMatch topW P r p then 1 else 0).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      cases hrr : xs[i].isRed
      · simp [domPairMatch, hrr]
      · cases hpr : p.isRed
        · have hnot : ¬ (i + 1 < 0) := Nat.not_lt_zero _
          have hPf : P xs[i].acc p.acc = false := by
            have h1 := hiff (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.succ_pos _) hrr hpr
            exact Bool.eq_false_iff.mpr fun ht => hnot (h1.mpr ht)
          simp only [domPairMatch, hxs_leaf xs[i] (List.getElem_mem hi), hp_leaf, domScore,
            add_zero, hPf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · simp [domPairMatch, hpr]
    -- Show `(p, xs)` contributes `if p.isRed then (xs.filter fun q => !q.isRed).length else 0`.
    have hp_xs : (xs.map fun b => if domPairMatch topW P p b then 1 else 0).sum =
        if p.isRed then (xs.filter fun q => !q.isRed).length else 0 := by
      cases hpr : p.isRed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        simp [domPairMatch, hpr]
      · simp only [↓reduceIte]
        have hlen_sum : ∀ (l : List DomPoint),
            (∀ j (hj : j < l.length), l[j].subId = id ∧ l[j].coords = [] ∧
              (l[j].isRed = false → P p.acc l[j].acc = true)) →
            (l.map fun b => if domPairMatch topW P p b then 1 else 0).sum =
              (l.filter fun q => !q.isRed).length := by
          intro l hl; induction l with
          | nil => simp
          | cons b t iht =>
            have hb0 := hl 0 (Nat.succ_pos _)
            simp only [List.getElem_cons_zero] at hb0
            rw [List.map_cons, List.sum_cons, List.filter_cons,
              iht fun j hj => hl (j + 1) (Nat.succ_lt_succ hj)]
            cases hbr : b.isRed
            · simp only [domPairMatch, hp_id, hb0.1, decide_true, hpr, hbr, Bool.not_false,
                hp_leaf, hb0.2.1, domScore, add_zero, hb0.2.2 hbr, Bool.and_self, ↓reduceIte,
                List.length_cons]; omega
            · simp only [domPairMatch, hbr, Bool.not_true, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hlen_sum xs fun j hj => ⟨hxs_id xs[j] (List.getElem_mem hj),
          hxs_leaf xs[j] (List.getElem_mem hj), fun hbj =>
            (hiff 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) hpr hbj).mp (Nat.succ_pos _)⟩
    rw [hxs_p, hp_xs, zero_add]


/-- `domScore` on reversed `gs.map fR` and `gs.map fB` equals the forward sum over `Fin gs.length`.
-/
lemma domScore_reverse_map {α : Type*} (topW : List ℤ) (gs : List α)
    (fR fB : α → ℤ) :
    domScore topW (gs.map fR).reverse (gs.map fB).reverse =
      ∑ r : Fin gs.length,
        if fB (gs.get r) ≤ fR (gs.get r) then topW.getD r.val 0 else 0 := by
  induction gs using List.reverseRecOn with
  | nil => simp [domScore]
  | append_singleton xs g ih =>
    simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, domScore, List.length_reverse, List.length_map, ih]
    have hlen : (xs ++ [g]).length = xs.length + 1 := by simp
    have hsum : (∑ r : Fin (xs ++ [g]).length,
        if fB ((xs ++ [g]).get r) ≤ fR ((xs ++ [g]).get r) then topW.getD r.val 0 else 0) =
      ∑ r : Fin (xs.length + 1),
        if fB ((xs ++ [g]).get ⟨r.val, r.isLt.trans_eq hlen.symm⟩) ≤
            fR ((xs ++ [g]).get ⟨r.val, r.isLt.trans_eq hlen.symm⟩) then topW.getD r.val 0 else 0 :=
      Finset.sum_bij (fun r _ => ⟨r.val, r.isLt.trans_eq hlen⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.val, r.isLt.trans_eq hlen.symm⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hsum, Fin.sum_univ_castSucc, add_comm]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      have hget : (xs ++ [g]).get ⟨r.castSucc.val, r.castSucc.isLt.trans_eq hlen.symm⟩ = xs.get r :=
        by
        simp only [List.get_eq_getElem, Fin.val_castSucc, List.getElem_append_left r.isLt]
      rw [hget]; rfl
    · have hget : (xs ++ [g]).get
          ⟨(Fin.last xs.length).val, (Fin.last xs.length).isLt.trans_eq hlen.symm⟩ = g := by
        simp only [List.get_eq_getElem, Fin.val_last,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rw [hget]; rfl


/-- `countLeafSorted` on a grouped leaf stream equals `domPairCount`. -/
lemma countLeafSorted_flatMap_range_eq_domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (N : ℕ) (grp : ℕ → List DomPoint)
    (hsub : ∀ id < N, ∀ p ∈ grp id, p.subId = id)
    (hleaf : ∀ id < N, ∀ p ∈ grp id, p.coords = [])
    (hord : ∀ id < N, ∀ (i j : ℕ) (hi : i < (grp id).length) (hj : j < (grp id).length),
      (grp id)[i].isRed = true → (grp id)[j].isRed = false →
        (i < j ↔ P (grp id)[i].acc (grp id)[j].acc = true)) :
    countLeafSorted ((List.range N).flatMap grp) =
      domPairCount topW P ((List.range N).flatMap grp) := by
  let groups : List (ℕ × List DomPoint) := (List.range N).map fun id => (id, grp id)
  have hflat : (List.range N).flatMap grp = groups.flatMap Prod.snd := by
    dsimp only [groups]; rw [List.flatMap_map]
  have hnd_g : (groups.map Prod.fst).Nodup := by
    dsimp only [groups]; rw [List.map_map]
    simpa only [Function.comp_def, List.map_id'] using List.nodup_range (n := N)
  rw [hflat, countLeafSorted_groups groups hnd_g
    (fun g hg p hp => by
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hg
      exact hsub id (List.mem_range.mp hid) p hp)]
  rw [← hflat, domPairCount_flatMap_disjoint topW P (List.range N) grp
    (fun i j hi hj hne p hp q hq => by
      have hi' : i < N := by simpa only [List.length_range] using hi
      have hj' : j < N := by simpa only [List.length_range] using hj
      rw [hsub _ (by simpa only [List.getElem_range] using hi') p hp,
        hsub _ (by simpa only [List.getElem_range] using hj') q hq]
      simp only [List.getElem_range]; exact hne)]
  dsimp only [groups]; rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun id hid => ?_)
  have hid' : id < N := List.mem_range.mp hid
  exact redBeforeBlueCount_eq_domPairCount topW P id (grp id) (hsub id hid') (hleaf id hid')
    (hord id hid')



section MultiTapeComplexity

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoded bit-length bound for `DomPoint`. -/
lemma length_encDomPoint_le (p : DomPoint) {Bsub Bcoord Bacc D : ℕ}
    (hsub : p.subId.size ≤ Bsub) (hlen : p.coords.length ≤ D)
    (hc : ∀ c ∈ p.coords, c.natAbs.size ≤ Bcoord) (hacc : p.acc.natAbs.size ≤ Bacc) :
    (encDomPoint p).length ≤ 10 * Bsub + 10 * D * (2 * Bcoord + 3) + 10 * Bacc + 30 := by
  have hcs : (encList encIntBin p.coords).length ≤ D * (2 * (Bcoord + 1) + 1) :=
    (length_encList_le encIntBin p.coords (b := Bcoord + 1) fun c hcm => by
      rw [length_encIntBin]; have := hc c hcm; omega).trans (Nat.mul_le_mul_right _ hlen)
  have hbool : (encBool p.isRed).length ≤ 2 := encBool_length_le_two p.isRed
  have hnat : (encNat p.subId).length = p.subId.size := by simp [Nat.size_eq_bits_len]
  have hint : (encIntBin p.acc).length = p.acc.natAbs.size + 1 := length_encIntBin p.acc
  have hrec : (encDomPoint p).length =
      2 * (encNat p.subId).length + 1 +
      (2 * (encBool p.isRed).length + 1 +
      (2 * (encList encIntBin p.coords).length + 1 + (encIntBin p.acc).length)) := by
    simp only [encDomPoint_apply, encDomPointFields, length_encProd]
  nlinarith

/-- Encoded bit-length bound for `DomPassParams`. -/
lemma length_encDomPassParams_le (par : DomPassParams) :
    (encDomPassParams par).length ≤
      2 * (encList encIntBin par.topWeights).length + 2 * par.bSub + 2 * par.bCoord +
        par.coordShift.natAbs.size + 10 := by
  have hrec : (encDomPassParams par).length =
      2 * (encList encIntBin par.topWeights).length + 1 +
      (2 * (encUnary par.bSub).length + 1 +
      (2 * (encUnary par.bCoord).length + 1 + (encIntBin par.coordShift).length)) := by
    simp only [encDomPassParams_apply, encDomPassParamsFields, length_encProd]
  simp only [encUnary_apply, List.length_replicate, length_encIntBin] at hrec
  omega

/-- `potFactor k d ≤ 2 * Nat.choose (k + d + 1) (d + 1)`. -/
lemma potFactor_le_two_mul_choose (k d : ℕ) :
    potFactor k d ≤ 2 * Nat.choose (k + d + 1) (d + 1) := by
  dsimp only [potFactor]; omega

private theorem computableInPolyTime_natBinEq {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a => f a == g a) encIn encBool := by
  have h := bool_and' (binary_le' hf hg) (binary_le' hg hf)
  refine h.of_enc_eq fun a => congrArg encBool ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq]
  omega

private theorem computableInPolyTime_domSortKeyItem :
    ComputableInPolyTime (fun q : DomPassParams × DomPoint => (domSortKey q.1 q.2, q.2))
      (encProd encDomPassParams encDomPoint) (encProd encBits encDomPoint) := by
  let encQ := encProd encDomPassParams encDomPoint
  have hpar : ComputableInPolyTime (fun q : DomPassParams × DomPoint => q.1) encQ
      encDomPassParams := fst _ _
  have hpt : ComputableInPolyTime (fun q : DomPassParams × DomPoint => q.2) encQ encDomPoint :=
    snd _ _
  have hhd : ComputableInPolyTime (fun q : DomPassParams × DomPoint => q.2.coords.headD 0)
      encQ encIntBin :=
    (headD (encA := encIntBin) (encL := encList encIntBin) (0 : ℤ)).comp
      (encDomPoint_coords_polyTime hpt)
  have hval : ComputableInPolyTime
      (fun q : DomPassParams × DomPoint => (q.2.coords.headD 0 + q.1.coordShift).toNat)
      encQ encNat :=
    intBin_toNat.comp (intBin_add' hhd (encDomPassParams_coordShift_polyTime hpar))
  have hb1 : ComputableInPolyTime
      (fun q : DomPassParams × DomPoint =>
        BitString.lowBits q.1.bCoord (q.2.coords.headD 0 + q.1.coordShift).toNat)
      encQ encBits :=
    bitsLow (encDomPassParams_bCoord_polyTime hpar) hval
  have hb2 : ComputableInPolyTime
      (fun q : DomPassParams × DomPoint => BitString.lowBits q.1.bSub q.2.subId)
      encQ encBits :=
    bitsLow (encDomPassParams_bSub_polyTime hpar) (encDomPoint_subId_polyTime hpt)
  have hkey : ComputableInPolyTime (fun q : DomPassParams × DomPoint => domSortKey q.1 q.2)
      encQ encBits :=
    bitsCons (encDomPoint_isRed_polyTime hpt) (bitsAppend hb1 hb2)
  exact hkey.prod hpt

private theorem computableInPolyTime_runLenNext :
    ComputableInPolyTime (fun q : RunLenState × Option DomPoint => runLenNext q.1 q.2)
      (encProd encRunLenState (encOption encDomPoint)) encRunLenState := by
  let encQ := encProd encRunLenState (encOption encDomPoint)
  have hst : ComputableInPolyTime (fun q : RunLenState × Option DomPoint => q.1)
      encQ encRunLenState := fst _ _
  have hopt : ComputableInPolyTime (fun q : RunLenState × Option DomPoint => q.2)
      encQ (encOption encDomPoint) := snd _ _
  let bodyFn (q : RunLenState × Option DomPoint) (p : DomPoint) : RunLenState :=
    if q.1.hasCur && (p.subId == q.1.curId) then ⟨true, q.1.curId, q.1.curCnt + 1⟩
    else ⟨true, p.subId, 1⟩
  have hsome : ComputableInPolyTime (fun r : (RunLenState × Option DomPoint) × DomPoint =>
    bodyFn r.1 r.2)
      (encProd encQ encDomPoint) encRunLenState := by
    have hst' : ComputableInPolyTime (fun r : (RunLenState × Option DomPoint) × DomPoint => r.1.1)
        (encProd encQ encDomPoint) encRunLenState := hst.comp (fst _ _)
    have hp : ComputableInPolyTime (fun r : (RunLenState × Option DomPoint) × DomPoint => r.2)
        (encProd encQ encDomPoint) encDomPoint := snd _ _
    have hcond := bool_and' (encRunLenState_hasCur_polyTime hst')
      (computableInPolyTime_natBinEq (encDomPoint_subId_polyTime hp)
        (encRunLenState_curId_polyTime hst'))
    have hthen := encRunLenState_mk_polyTime (const true) (encRunLenState_curId_polyTime hst')
      (binary_add' (encRunLenState_curCnt_polyTime hst') (const 1))
    have helse := encRunLenState_mk_polyTime (const true) (encDomPoint_subId_polyTime hp) (const 1)
    exact hcond.ite' hthen helse
  have h := hopt.optionElimWithInput (body := bodyFn) (const (⟨false, 0, 0⟩ : RunLenState)) hsome
  refine h.of_enc_eq fun ⟨st, o⟩ => ?_
  cases o <;> rfl

private theorem computableInPolyTime_runLenEmit :
    ComputableInPolyTime (fun q : RunLenState × Option DomPoint => runLenEmit q.1 q.2)
      (encProd encRunLenState (encOption encDomPoint)) (encList (encProd encNat encNat)) := by
  let encQ := encProd encRunLenState (encOption encDomPoint)
  let encOut := encList (encProd encNat encNat)
  have hst : ComputableInPolyTime (fun q : RunLenState × Option DomPoint => q.1)
      encQ encRunLenState := fst _ _
  have hopt : ComputableInPolyTime (fun q : RunLenState × Option DomPoint => q.2)
      encQ (encOption encDomPoint) := snd _ _
  have hsing : ComputableInPolyTime (fun q : RunLenState × Option DomPoint =>
    [(q.1.curId, q.1.curCnt)])
      encQ encOut :=
    ((encRunLenState_curId_polyTime hst).prod (encRunLenState_curCnt_polyTime hst)).cons' (const [])
  have hnone := (encRunLenState_hasCur_polyTime hst).ite' hsing (const ([] : List (ℕ × ℕ)))
  let bodyFn (q : RunLenState × Option DomPoint) (p : DomPoint) : List (ℕ × ℕ) :=
    if q.1.hasCur && (p.subId == q.1.curId) then []
    else if q.1.hasCur then [(q.1.curId, q.1.curCnt)] else []
  have hsome : ComputableInPolyTime (fun r : (RunLenState × Option DomPoint) × DomPoint =>
    bodyFn r.1 r.2)
      (encProd encQ encDomPoint) encOut := by
    have hst' := hst.comp (fst encQ encDomPoint)
    have hp := snd encQ encDomPoint
    have hcond := bool_and' (encRunLenState_hasCur_polyTime hst')
      (computableInPolyTime_natBinEq (encDomPoint_subId_polyTime hp)
        (encRunLenState_curId_polyTime hst'))
    have hsing' : ComputableInPolyTime
        (fun r : (RunLenState × Option DomPoint) × DomPoint => [(r.1.1.curId, r.1.1.curCnt)])
        (encProd encQ encDomPoint) encOut :=
      ((encRunLenState_curId_polyTime hst').prod
        (encRunLenState_curCnt_polyTime hst')).cons' (const [])
    exact hcond.ite' (const [])
      ((encRunLenState_hasCur_polyTime hst').ite' hsing' (const []))
  have h := hopt.optionElimWithInput (body := bodyFn) hnone hsome
  refine h.of_enc_eq fun ⟨st, o⟩ => ?_
  cases o <;> rfl

private theorem computableInPolyTime_splitNextPair :
    ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => (q.1.1, splitNext q.1.2 q.2))
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encProd (encList encIntBin) encSplitState) := by
  let encS := encProd (encList encIntBin) encSplitState
  let encI := encSum encNat encDomPoint
  let encQ := encProd encS encI
  have htw : ComputableInPolyTime (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => q.1.1)
      encQ (encList encIntBin) := (fst (encList encIntBin) encSplitState).comp (fst encS encI)
  have hst : ComputableInPolyTime (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => q.1.2)
      encQ encSplitState := (snd (encList encIntBin) encSplitState).comp (fst encS encI)
  have hitem : ComputableInPolyTime (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => q.2)
      encQ encI := snd encS encI
  let leftFn (_ : (List ℤ × SplitState) × Sum ℕ DomPoint) (len : ℕ) : SplitState := ⟨len, 0⟩
  let rightFn (q : (List ℤ × SplitState) × Sum ℕ DomPoint) (_ : DomPoint) : SplitState :=
    ⟨q.1.2.curLen, q.1.2.pos + 1⟩
  have hleft : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × ℕ => leftFn r.1 r.2)
      (encProd encQ encNat) encSplitState :=
    encSplitState_mk_polyTime (snd encQ encNat) (const 0)
  have hright : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint => rightFn r.1 r.2)
      (encProd encQ encDomPoint) encSplitState :=
    encSplitState_mk_polyTime
      (encSplitState_curLen_polyTime (hst.comp (fst encQ encDomPoint)))
      (binary_add' (encSplitState_pos_polyTime (hst.comp (fst encQ encDomPoint))) (const 1))
  have hnext : ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => splitNext q.1.2 q.2) encQ encSplitState :=
    (hitem.sumElimWithInput (left := leftFn) (right := rightFn) hleft hright).of_enc_eq
      fun ⟨⟨_, st⟩, x⟩ => by cases x <;> rfl
  exact htw.prod hnext

private theorem computableInPolyTime_splitEmitPair :
    ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => splitEmit q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encList encDomPoint) := by
  let encS := encProd (encList encIntBin) encSplitState
  let encI := encSum encNat encDomPoint
  let encQ := encProd encS encI
  have htw : ComputableInPolyTime (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => q.1.1)
      encQ (encList encIntBin) := (fst (encList encIntBin) encSplitState).comp (fst encS encI)
  have hst : ComputableInPolyTime (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => q.1.2)
      encQ encSplitState := (snd (encList encIntBin) encSplitState).comp (fst encS encI)
  have hitem : ComputableInPolyTime (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => q.2)
      encQ encI := snd encS encI
  let rightFn (q : (List ℤ × SplitState) × Sum ℕ DomPoint) (p : DomPoint) : List DomPoint :=
    if p.coords.isEmpty then [⟨4 * p.subId, p.isRed, [], p.acc⟩]
    else if decide (q.1.2.curLen ≤ 1) then []
    else
      let rest := p.coords.tail
      let mid := q.1.2.curLen >>> 1
      let wj := q.1.1.getD rest.length 0
      if decide (q.1.2.pos < mid) then
        if p.isRed then
          [⟨4 * p.subId, true, p.coords, p.acc⟩, ⟨4 * p.subId + 3, true, rest, p.acc⟩]
        else
          [⟨4 * p.subId, false, p.coords, p.acc⟩, ⟨4 * p.subId + 2, false, rest, p.acc⟩]
      else
        if p.isRed then
          [⟨4 * p.subId + 1, true, p.coords, p.acc⟩,
           ⟨4 * p.subId + 2, true, rest, p.acc + wj⟩]
        else
          [⟨4 * p.subId + 1, false, p.coords, p.acc⟩, ⟨4 * p.subId + 3, false, rest, p.acc⟩]
  have hright : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint => rightFn r.1 r.2)
      (encProd encQ encDomPoint) (encList encDomPoint) := by
    let encR := encProd encQ encDomPoint
    have htw' := htw.comp (fst encQ encDomPoint)
    have hst' := hst.comp (fst encQ encDomPoint)
    have hp := snd encQ encDomPoint
    have hsub := encDomPoint_subId_polyTime hp
    have hred := encDomPoint_isRed_polyTime hp
    have hcs := encDomPoint_coords_polyTime hp
    have hacc := encDomPoint_acc_polyTime hp
    have h4sub := binary_mul' (const 4) hsub
    have h4s1 := binary_add' h4sub (const 1)
    have h4s2 := binary_add' h4sub (const 2)
    have h4s3 := binary_add' h4sub (const 3)
    have hrest := (listTail encIntBin).comp hcs
    have hrestLen := (length encIntBin).comp hrest
    have hwj : ComputableInPolyTime (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        r.1.1.1.getD r.2.coords.tail.length 0) encR encIntBin :=
      (listGetD (encA := encIntBin) (encL := encList encIntBin) (0 : ℤ)).comp (htw'.prod hrestLen)
    have hmid := binary_shiftRight' (encSplitState_curLen_polyTime hst') (const 1)
    have hleaf := (encDomPoint_mk_polyTime h4sub hred (const []) hacc).cons' (const [])
    have hlt_r := (encDomPoint_mk_polyTime h4sub (const true) hcs hacc).cons'
      ((encDomPoint_mk_polyTime h4s3 (const true) hrest hacc).cons' (const []))
    have hlt_b := (encDomPoint_mk_polyTime h4sub (const false) hcs hacc).cons'
      ((encDomPoint_mk_polyTime h4s2 (const false) hrest hacc).cons' (const []))
    have hge_r := (encDomPoint_mk_polyTime h4s1 (const true) hcs hacc).cons'
      ((encDomPoint_mk_polyTime h4s2 (const true) hrest (intBin_add' hacc hwj)).cons' (const []))
    have hge_b := (encDomPoint_mk_polyTime h4s1 (const false) hcs hacc).cons'
      ((encDomPoint_mk_polyTime h4s3 (const false) hrest hacc).cons' (const []))
    have hinner := (binary_lt' (encSplitState_pos_polyTime hst') hmid).ite'
      (hred.ite' hlt_r hlt_b) (hred.ite' hge_r hge_b)
    exact ((listIsEmpty' encIntBin).comp hcs).ite' hleaf
      ((binary_le' (encSplitState_curLen_polyTime hst') (const 1)).ite' (const []) hinner)
  have h := hitem.sumElimWithInput (left := fun _ _ => []) (right := rightFn)
    (const ([] : List DomPoint)) hright
  refine h.of_enc_eq fun ⟨⟨tw, st⟩, x⟩ => congrArg (encList encDomPoint) ?_
  cases x with
  | inl _ => rfl
  | inr p =>
    simp only [Sum.elim_inr, splitEmit, rightFn]
    cases hc : p.coords with
    | nil => simp
    | cons a rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        decide_eq_true_eq, Nat.shiftRight_one]


private theorem computableInPolyTime_leafTallyNextOpt :
    ComputableInPolyTime
      (fun q : LeafTallyState × Option DomPoint =>
        match q.2 with | some p => leafTallyStep q.1 p | none => q.1)
      (encProd encLeafTallyState (encOption encDomPoint)) encLeafTallyState := by
  let encQ := encProd encLeafTallyState (encOption encDomPoint)
  have hst := fst encLeafTallyState (encOption encDomPoint)
  have hopt := snd encLeafTallyState (encOption encDomPoint)
  let bodyFn (q : LeafTallyState × Option DomPoint) (p : DomPoint) : LeafTallyState :=
    leafTallyStep q.1 p
  have hsome : ComputableInPolyTime
      (fun r : (LeafTallyState × Option DomPoint) × DomPoint => bodyFn r.1 r.2)
      (encProd encQ encDomPoint) encLeafTallyState := by
    have hst' := hst.comp (fst encQ encDomPoint)
    have hp := snd encQ encDomPoint
    have hsame := bool_and' (encLeafTallyState_hasCur_polyTime hst')
      (computableInPolyTime_natBinEq (encDomPoint_subId_polyTime hp)
        (encLeafTallyState_curId_polyTime hst'))
    have hseen := hsame.ite' (encLeafTallyState_seenRed_polyTime hst') (const 0)
    have htot := encLeafTallyState_total_polyTime hst'
    have hred := encLeafTallyState_mk_polyTime (const true) (encDomPoint_subId_polyTime hp)
      (binary_add' hseen (const 1)) htot
    have hblue := encLeafTallyState_mk_polyTime (const true) (encDomPoint_subId_polyTime hp)
      hseen (binary_add' htot hseen)
    exact (encDomPoint_isRed_polyTime hp).ite' hred hblue
  exact (hopt.optionElimWithInput (body := bodyFn) hst hsome).of_enc_eq fun ⟨st, o⟩ => by
    cases o <;> rfl

private theorem computableInPolyTime_leafTallyEmitOpt :
    ComputableInPolyTime
      (fun q : LeafTallyState × Option DomPoint =>
        match q.2 with | some _ => [] | none => [q.1.total])
      (encProd encLeafTallyState (encOption encDomPoint)) (encList encNat) := by
  have hst := fst encLeafTallyState (encOption encDomPoint)
  have hopt := snd encLeafTallyState (encOption encDomPoint)
  have hnone := (encLeafTallyState_total_polyTime hst).cons' (const [])
  exact (hopt.optionElimWithInput (body := fun _ _ => ([] : List ℕ)) hnone
    (const ([] : List ℕ))).of_enc_eq fun ⟨st, o⟩ => by cases o <;> rfl


private lemma computeRunLengths_bounds (pts : List DomPoint) :
    (computeRunLengths pts).length ≤ pts.length + 1 ∧
      ∀ q ∈ computeRunLengths pts,
        q.1 ≤ listMax (fun p => p.subId) pts ∧ q.2 ≤ pts.length + 1 := by
  have hgo : ∀ (xs : List (Option DomPoint)) (st : RunLenState),
      st.curId ≤ listMax (fun p => p.subId) pts →
      (∀ p, some p ∈ xs → p ∈ pts) →
      (computeRunLengths.go st xs).length ≤ xs.length ∧
        ∀ q ∈ computeRunLengths.go st xs,
          q.1 ≤ listMax (fun p => p.subId) pts ∧ q.2 ≤ st.curCnt + xs.length := by
    intro xs; induction xs with
    | nil => intro st _ _; simp [computeRunLengths.go]
    | cons x xs ih =>
      intro st hid hmem
      have hxs : ∀ p, some p ∈ xs → p ∈ pts := fun p hp => hmem p (List.mem_cons_of_mem _ hp)
      rw [computeRunLengths.go, List.length_append, List.length_cons]
      cases x with
      | none =>
        obtain ⟨h1a, h1b⟩ := ih ⟨false, 0, 0⟩ (Nat.zero_le _) hxs
        dsimp only [runLenEmit, runLenNext]
        split_ifs
        · refine ⟨by simp; omega, fun q hq => ?_⟩
          rcases List.mem_append.mp hq with hq1 | hq2
          · simp only [List.mem_singleton] at hq1; rw [hq1]; exact ⟨hid, by omega⟩
          · obtain ⟨ha, hb⟩ := h1b q hq2; dsimp only at hb; exact ⟨ha, by omega⟩
        · refine ⟨by simp; omega, fun q hq => ?_⟩
          rcases List.mem_append.mp hq with hq1 | hq2
          · cases hq1
          · obtain ⟨ha, hb⟩ := h1b q hq2; dsimp only at hb; exact ⟨ha, by omega⟩
      | some p =>
        have hp_le : p.subId ≤ listMax (fun q => q.subId) pts :=
          le_listMax (f := fun q => q.subId) (hmem p (List.mem_cons_self ..))
        dsimp only [runLenEmit, runLenNext]
        split_ifs
        · obtain ⟨h1a, h1b⟩ := ih ⟨true, st.curId, st.curCnt + 1⟩ hid hxs
          refine ⟨by simp; omega, fun q hq => ?_⟩
          rcases List.mem_append.mp hq with hq1 | hq2
          · cases hq1
          · obtain ⟨ha, hb⟩ := h1b q hq2; dsimp only at hb; exact ⟨ha, by omega⟩
        · obtain ⟨h1a, h1b⟩ := ih ⟨true, p.subId, 1⟩ hp_le hxs
          refine ⟨by simp; omega, fun q hq => ?_⟩
          rcases List.mem_append.mp hq with hq1 | hq2
          · simp only [List.mem_singleton] at hq1; rw [hq1]; exact ⟨hid, by omega⟩
          · obtain ⟨ha, hb⟩ := h1b q hq2; dsimp only at hb; exact ⟨ha, by omega⟩
        · obtain ⟨h1a, h1b⟩ := ih ⟨true, p.subId, 1⟩ hp_le hxs
          refine ⟨by simp; omega, fun q hq => ?_⟩
          rcases List.mem_append.mp hq with hq1 | hq2
          · cases hq1
          · obtain ⟨ha, hb⟩ := h1b q hq2; dsimp only at hb; exact ⟨ha, by omega⟩
  have hmem0 : ∀ p, some p ∈ pts.map some ++ [none] → p ∈ pts := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h1
    · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h1; cases heq; exact hq
    · simp at h1
  have h := hgo (pts.map some ++ [none]) ⟨false, 0, 0⟩ (Nat.zero_le _) hmem0
  simp only [List.length_append, List.length_map, List.length_singleton, zero_add] at h
  exact h

/-- Combined scale parameter bounding parameter, element, and log-list-length sizes in one pass. -/
@[expose] def passScale (par : DomPassParams) (pts : List DomPoint) : ℕ :=
  (encDomPassParams par).length + listMax (fun p => (encDomPoint p).length) pts +
    Nat.size (pts.length + 1) + 1

private lemma subId_size_le_encDomPoint (p : DomPoint) :
    p.subId.size ≤ (encDomPoint p).length := by
  have h := encDomPoint_subId_length_le p
  simpa only [encNat_apply, Nat.size_eq_bits_len] using h

private lemma listMax_subId_size_le (pts : List DomPoint) :
    (listMax (fun p => p.subId) pts).size ≤ listMax (fun p => (encDomPoint p).length) pts := by
  induction pts with
  | nil => simp [listMax]
  | cons p xs ih =>
    simp only [listMax, List.map_cons, List.foldr_cons]
    have h1 := subId_size_le_encDomPoint p
    rcases le_total p.subId (List.foldr max 0 (List.map (fun q => q.subId) xs)) with hle | hle
    · rw [Nat.max_eq_right hle]; exact ih.trans (Nat.le_max_right _ _)
    · rw [Nat.max_eq_left hle]; exact h1.trans (Nat.le_max_left _ _)

private theorem computableInO_stateAppendNone {σ : Type} (encσ : σ ↪ List Bool) (init : σ) :
    ∃ d ≥ 2, ComputableInO (fun pts : List DomPoint => (init, pts.map some ++ [none]))
      (encList encDomPoint) (encStateStream encσ (encOption encDomPoint))
      (fun pts => (pts.length + 1) * (listMax (fun p => (encDomPoint p).length) pts + 1) ^ d)
      (fun pts => (pts.length + 1) * (listMax (fun p => (encDomPoint p).length) pts + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := ComputableInO.streamMap (f := Option.some (α := DomPoint))
    (optionSome encDomPoint)
  let d := max dm 2
  have h := (ComputableInO.constZero (encMid := encσ) init).prod
    (ComputableInO.snoc'.comp (hm.prod
      (ComputableInO.constZero (encMid := encOption encDomPoint) (none : Option DomPoint))))
  refine ⟨d, le_max_right _ _, h.weaken ⟨16, fun pts => ?_⟩ ⟨16, fun pts => ?_⟩⟩
  all_goals
    set M0 := listMax (fun p => (encDomPoint p).length) pts + 1
    set U := (pts.length + 1) * M0 ^ d
    have hM0_1 : 1 ≤ M0 := by dsimp only [M0]; omega
    have hM0_pow : M0 ≤ M0 ^ d := Nat.le_self_pow (by dsimp only [d]; omega) M0
    have hM0_dm : M0 ^ dm ≤ M0 ^ d := Nat.pow_le_pow_right hM0_1 (le_max_left _ _)
    have hlen_m : (encList (encOption encDomPoint) (pts.map some)).length ≤
        pts.length * (2 * M0 + 1) := by
      refine (length_encList_le (encOption encDomPoint) (pts.map some) (b := M0)
        fun o ho => ?_).trans (by rw [List.length_map])
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
      rw [encOption_some, List.length_cons]
      have := le_listMax (f := fun q => (encDomPoint q).length) hp; dsimp only [M0]; omega
    have hlen_p : (encList encDomPoint pts).length ≤ pts.length * (2 * M0 + 1) :=
      length_encList_le encDomPoint pts fun p hp =>
        (le_listMax (f := fun q => (encDomPoint q).length) hp).trans (by dsimp only [M0]; omega)
    have hmul : pts.length * (2 * M0 + 1) ≤ 3 * U := by
      calc _ ≤ (pts.length + 1) * (3 * M0 ^ d) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 3 * U := by dsimp only [U]; ring
    have hmul_dm : (pts.length + 1) *
        (listMax (fun a => (encDomPoint a).length) pts + 1) ^ dm ≤ U :=
      Nat.mul_le_mul_left _ hM0_dm
    have hpos : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hM0_1)
    dsimp only [Function.comp_apply]
    rw [length_encProd]; simp only [encOption_none, List.length_nil]
    change _ ≤ 16 * (U + 1)
    omega

private lemma listMax_appendNone_le (pts : List DomPoint) :
    listMax (fun o => (encOption encDomPoint o).length) (pts.map some ++ [none]) ≤
      listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1 := by
  refine listMax_le fun o ho => ?_
  rcases List.mem_append.mp ho with h1 | h1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
    rw [encOption_some, List.length_cons]
    have := le_listMax (f := fun q => (encDomPoint q).length) hp; omega
  · simp only [List.mem_singleton] at h1; rw [h1, encOption_none, List.length_nil]; omega

private lemma size_appendNone_le (pts : List DomPoint) :
    Nat.size ((pts.map some ++ [none]).length + 1) ≤ Nat.size (pts.length + 1) + 1 := by
  simp only [List.length_append, List.length_map, List.length_singleton]
  have h1 : (pts.length + 1 + 1).size ≤ max (pts.length + 1).size (1 : ℕ).size + 1 :=
    Nat.size_add_le_max (pts.length + 1) 1
  have h2 : (1 : ℕ).size = 1 := by decide
  have h3 : 1 ≤ Nat.size (pts.length + 1) := Nat.size_pos.mpr (Nat.succ_pos _)
  omega

private theorem computableInO_appendNoneStreamFold {σ β : Type}
    (encσ : σ ↪ List Bool) (encB : β ↪ List Bool) (init : σ)
    {g : σ × List (Option DomPoint) → List β}
    {lMax : σ × List (Option DomPoint) → ℕ} {df C : ℕ} (hC : 1 ≤ C)
    (hsf : ComputableInO g (encStateStream encσ (encOption encDomPoint)) (encList encB)
      (fun q => (encStateStream encσ (encOption encDomPoint) q).length +
        (q.2.length + 1) * (lMax q + 1) ^ df)
      (fun q => (lMax q + 1) ^ df + (q.2.length + 1) * (lMax q + 1)))
    (hlmax : ∀ pts : List DomPoint,
      lMax (init, pts.map some ++ [none]) + 1 ≤
        C * (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1)) :
    ∃ D, 2 ≤ D ∧ ComputableInO (fun pts : List DomPoint => g (init, pts.map some ++ [none]))
      (encList encDomPoint) (encList encB)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ D)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ D) := by
  obtain ⟨dm1, _, hprep⟩ := computableInO_stateAppendNone encσ init
  let D := dm1 + df + 2
  let K := (encσ init).length
  have hcomp := (hsf.comp hprep).of_enc_eq fun _ => rfl
  refine ⟨D, by dsimp only [D]; omega, hcomp.weaken
    ⟨4 * C ^ D + 4 * K + 2 * C + 20, fun pts => ?_⟩
    ⟨4 * C ^ D + 4 * K + 2 * C + 20, fun pts => ?_⟩⟩
  all_goals
    set M := listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1
    set U := (pts.length + 1) * M ^ D
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hU1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hM1)
    have hopt_max : listMax (fun o => (encOption encDomPoint o).length)
        (pts.map some ++ [none]) ≤ M := listMax_appendNone_le pts
    have hlmax_le : lMax (init, pts.map some ++ [none]) + 1 ≤ C * M := hlmax pts
    have hpow_lmax : (lMax (init, pts.map some ++ [none]) + 1) ^ df ≤ C ^ D * M ^ D :=
      calc _ ≤ (C * M) ^ df := Nat.pow_le_pow_left hlmax_le df
        _ = C ^ df * M ^ df := Nat.mul_pow _ _ _
        _ ≤ C ^ D * M ^ D :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hC (by dsimp only [D]; omega))
            (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
    have hpow_dm : (listMax (fun p => (encDomPoint p).length) pts + 1) ^ dm1 ≤ M ^ D :=
      (Nat.pow_le_pow_left (by dsimp only [M]; omega) dm1).trans
        (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
    have hpow_1 : M ≤ M ^ D := Nat.le_self_pow (by dsimp only [D]; omega) M
    have hlen_st : (encStateStream encσ (encOption encDomPoint)
        (init, pts.map some ++ [none])).length ≤ 2 * (K * U) + 4 * U := by
      dsimp only [encStateStream]; rw [length_encProd]
      have hl := length_encList_le (encOption encDomPoint) (pts.map some ++ [none]) (b := M)
        fun o ho => (le_listMax (f := fun o => (encOption encDomPoint o).length) ho).trans hopt_max
      simp only [List.length_append, List.length_map, List.length_singleton] at hl
      have h1 : (pts.length + 1) * (2 * M + 1) ≤ 3 * U := by
        calc _ ≤ (pts.length + 1) * (3 * M ^ D) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * U := by dsimp only [U]; ring
      have hKU : K ≤ K * U := Nat.le_mul_of_pos_right K hU1
      dsimp only at hl ⊢; change 2 * K + 1 + _ ≤ _; omega
    have hlen_in : (pts.map some ++ [none]).length + 1 ≤ 2 * (pts.length + 1) := by simp
    have hmul_df : ((pts.map some ++ [none]).length + 1) *
        (lMax (init, pts.map some ++ [none]) + 1) ^ df ≤ 2 * (C ^ D * U) := by
      calc _ ≤ (2 * (pts.length + 1)) * (C ^ D * M ^ D) := Nat.mul_le_mul hlen_in hpow_lmax
        _ = 2 * (C ^ D * U) := by dsimp only [U]; ring
    have hmul_dm : (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + 1) ^ dm1 ≤ U :=
      Nat.mul_le_mul_left _ hpow_dm
    have hmul_B : ((pts.map some ++ [none]).length + 1) *
        (lMax (init, pts.map some ++ [none]) + 1) ≤ 2 * (C * U) := by
      calc _ ≤ (2 * (pts.length + 1)) * (C * M ^ D) :=
            Nat.mul_le_mul hlen_in (hlmax_le.trans (Nat.mul_le_mul_left C hpow_1))
        _ = 2 * (C * U) := by dsimp only [U]; ring
    have hmul_sp : (lMax (init, pts.map some ++ [none]) + 1) ^ df ≤ C ^ D * U :=
      hpow_lmax.trans (Nat.mul_le_mul_left (C ^ D) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have htot : (4 * C ^ D + 4 * K + 2 * C + 20) * (U + 1) =
        4 * (C ^ D * U) + 4 * (K * U) + 2 * (C * U) + 20 * U +
          (4 * C ^ D + 4 * K + 2 * C + 20) := by ring
    dsimp only [Function.comp_apply, U, M] at hlen_st hmul_df hmul_dm hmul_B hmul_sp htot ⊢
    rw [htot]; omega

private theorem computableInO_computeRunLengths :
    ∃ d, ComputableInO computeRunLengths (encList encDomPoint) (encList (encProd encNat encNat))
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d) := by
  let encSt := encStateStream encRunLenState (encOption encDomPoint)
  let goFn (q : RunLenState × List (Option DomPoint)) : List (ℕ × ℕ) :=
    computeRunLengths.go q.1 q.2
  have hgo_emit (q : RunLenState × List (Option DomPoint)) :
      encList (encProd encNat encNat) (goFn q) =
        streamEmit (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
          (fun r => encList (encProd encNat encNat) (runLenEmit r.1 r.2)) q.1 q.2 := by
    rcases q with ⟨st, xs⟩
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih => simp only [goFn, computeRunLengths.go, encList_append, streamEmit, ih]
  let lMaxSt (q : RunLenState × List (Option DomPoint)) : ℕ :=
    10 * ((encRunLenState q.1).length + listMax (fun o => (encOption encDomPoint o).length) q.2 +
      Nat.size (q.2.length + 1) + 1)
  have hstate_le (q : RunLenState × List (Option DomPoint)) (j : ℕ) (_ : j ≤ q.2.length) :
      (encRunLenState (streamState q.1
        (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2) q.2 j)).length ≤
      lMaxSt q := by
    have hfold : ∀ (xs : List (Option DomPoint)) (st : RunLenState),
        (xs.foldl runLenNext st).curId.size ≤
          max st.curId.size (listMax (fun o => (encOption encDomPoint o).length) xs) ∧
        (xs.foldl runLenNext st).curCnt ≤ st.curCnt + xs.length := by
      intro xs; induction xs with
      | nil => intro st; exact ⟨le_max_left _ _, Nat.le_add_right _ _⟩
      | cons x xs ih =>
        intro st; rw [List.foldl_cons, List.length_cons]
        cases x with
        | none =>
          dsimp only [runLenNext]
          obtain ⟨h1a, h1b⟩ := ih ⟨false, 0, 0⟩
          dsimp only at h1a h1b
          refine ⟨h1a.trans ?_, by omega⟩
          simp only [Nat.size_zero, Nat.zero_max, listMax, List.map_cons, List.foldr_cons]
          exact (le_max_right _ _).trans (le_max_right _ _)
        | some p =>
          have hp_sz : p.subId.size ≤ (encOption encDomPoint (some p)).length := by
            rw [encOption_some, List.length_cons]
            exact (subId_size_le_encDomPoint p).trans (Nat.le_succ _)
          dsimp only [runLenNext]; split_ifs
          · obtain ⟨h1a, h1b⟩ := ih ⟨true, st.curId, st.curCnt + 1⟩
            dsimp only at h1a h1b
            refine ⟨h1a.trans ?_, by omega⟩
            simp only [listMax, List.map_cons, List.foldr_cons]
            exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
          · obtain ⟨h1a, h1b⟩ := ih ⟨true, p.subId, 1⟩
            dsimp only at h1a h1b
            refine ⟨h1a.trans ?_, by omega⟩
            simp only [listMax, List.map_cons, List.foldr_cons]
            exact max_le (hp_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
              ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨h1a, h1b⟩ := hfold (q.2.take j) q.1
    have htake_max : listMax (fun o => (encOption encDomPoint o).length) (q.2.take j) ≤
        listMax (fun o => (encOption encDomPoint o).length) q.2 :=
      listMax_le fun o ho => le_listMax (f := fun o => (encOption encDomPoint o).length)
        (List.mem_of_mem_take ho)
    have hst_id : q.1.curId.size ≤ (encRunLenState q.1).length := by
      have := encRunLenState_curId_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hst_cnt : q.1.curCnt.size ≤ (encRunLenState q.1).length := by
      have := encRunLenState_curCnt_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    set s := streamState q.1 (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2) q.2 j
    have hs_eq : s = (q.2.take j).foldl runLenNext q.1 := rfl
    have hlen_tk : (q.2.take j).length ≤ q.2.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hcnt_sz : s.curCnt.size ≤ (encRunLenState q.1).length + Nat.size (q.2.length + 1) + 1 := by
      have hle : s.curCnt ≤ q.1.curCnt + q.2.length := (hs_eq ▸ h1b).trans (by omega)
      have ha : s.curCnt.size ≤ max q.1.curCnt.size q.2.length.size + 1 :=
        (Nat.size_le_size hle).trans (Nat.size_add_le_max q.1.curCnt q.2.length)
      have hq2 : q.2.length.size ≤ (q.2.length + 1).size := Nat.size_le_size (Nat.le_succ _)
      omega
    have hrec : (encRunLenState s).length =
        2 * (encBool s.hasCur).length + 1 +
        (2 * (encNat s.curId).length + 1 + (encNat s.curCnt).length) := by
      simp only [encRunLenState_apply, encRunLenStateFields, length_encProd]
    have hb := encBool_length_le_two s.hasCur
    have hn1 : (encNat s.curId).length = s.curId.size := by simp [Nat.size_eq_bits_len]
    have hn2 : (encNat s.curCnt).length = s.curCnt.size := by simp [Nat.size_eq_bits_len]
    have hid_le : s.curId.size ≤ (encRunLenState q.1).length +
        listMax (fun o => (encOption encDomPoint o).length) q.2 := by
      have h := hs_eq ▸ h1a; omega
    dsimp only [lMaxSt]; omega
  have hout_le (q : RunLenState × List (Option DomPoint)) :
      (encList (encProd encNat encNat) (goFn q)).length ≤
        (q.2.length + 1) * (4 * lMaxSt q + 4) := by
    have hgo_b : ∀ (xs : List (Option DomPoint)) (st : RunLenState),
        (computeRunLengths.go st xs).length ≤ xs.length ∧
        ∀ p ∈ computeRunLengths.go st xs,
          p.1.size ≤ max st.curId.size (listMax (fun o => (encOption encDomPoint o).length) xs) ∧
          p.2 ≤ st.curCnt + xs.length := by
      intro xs; induction xs with
      | nil => intro st; simp [computeRunLengths.go]
      | cons x xs ih =>
        intro st; rw [computeRunLengths.go, List.length_append, List.length_cons]
        cases x with
        | none =>
          obtain ⟨h1a, h1b⟩ := ih ⟨false, 0, 0⟩
          dsimp only [runLenEmit, runLenNext]; split_ifs
          · refine ⟨by simp; omega, fun p hp => ?_⟩
            rcases List.mem_append.mp hp with hp1 | hp2
            · simp only [List.mem_singleton] at hp1; rw [hp1]; exact ⟨le_max_left _ _, by omega⟩
            · obtain ⟨ha, hb⟩ := h1b p hp2; dsimp only at ha hb
              refine ⟨ha.trans ?_, by omega⟩
              simp only [Nat.size_zero, Nat.zero_max, listMax, List.map_cons, List.foldr_cons]
              exact (le_max_right _ _).trans (le_max_right _ _)
          · refine ⟨by simp; omega, fun p hp => ?_⟩
            rcases List.mem_append.mp hp with hp1 | hp2
            · cases hp1
            · obtain ⟨ha, hb⟩ := h1b p hp2; dsimp only at ha hb
              refine ⟨ha.trans ?_, by omega⟩
              simp only [Nat.size_zero, Nat.zero_max, listMax, List.map_cons, List.foldr_cons]
              exact (le_max_right _ _).trans (le_max_right _ _)
        | some pt =>
          have hpt_sz : pt.subId.size ≤ (encOption encDomPoint (some pt)).length := by
            rw [encOption_some, List.length_cons]
            exact (subId_size_le_encDomPoint pt).trans (Nat.le_succ _)
          dsimp only [runLenEmit, runLenNext]; split_ifs
          · obtain ⟨h1a, h1b⟩ := ih ⟨true, st.curId, st.curCnt + 1⟩
            refine ⟨by simp; omega, fun p hp => ?_⟩
            rcases List.mem_append.mp hp with hp1 | hp2
            · cases hp1
            · obtain ⟨ha, hb⟩ := h1b p hp2; dsimp only at ha hb
              refine ⟨ha.trans ?_, by omega⟩
              simp only [listMax, List.map_cons, List.foldr_cons]
              exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
          · obtain ⟨h1a, h1b⟩ := ih ⟨true, pt.subId, 1⟩
            refine ⟨by simp; omega, fun p hp => ?_⟩
            rcases List.mem_append.mp hp with hp1 | hp2
            · simp only [List.mem_singleton] at hp1; rw [hp1]; exact ⟨le_max_left _ _, by omega⟩
            · obtain ⟨ha, hb⟩ := h1b p hp2; dsimp only at ha hb
              refine ⟨ha.trans ?_, by omega⟩
              simp only [listMax, List.map_cons, List.foldr_cons]
              exact max_le (hpt_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
                ((le_max_right _ _).trans (le_max_right _ _))
          · obtain ⟨h1a, h1b⟩ := ih ⟨true, pt.subId, 1⟩
            refine ⟨by simp; omega, fun p hp => ?_⟩
            rcases List.mem_append.mp hp with hp1 | hp2
            · cases hp1
            · obtain ⟨ha, hb⟩ := h1b p hp2; dsimp only at ha hb
              refine ⟨ha.trans ?_, by omega⟩
              simp only [listMax, List.map_cons, List.foldr_cons]
              exact max_le (hpt_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
                ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨hba, hbb⟩ := hgo_b q.2 q.1
    have hst_id : q.1.curId.size ≤ (encRunLenState q.1).length := by
      have := encRunLenState_curId_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hst_cnt : q.1.curCnt.size ≤ (encRunLenState q.1).length := by
      have := encRunLenState_curCnt_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hitem : ∀ p ∈ goFn q, (encProd encNat encNat p).length ≤ 2 * lMaxSt q := fun p hp => by
      obtain ⟨ha, hb⟩ := hbb p hp
      rw [length_encProd]; simp only [encNat_apply, Nat.size_eq_bits_len]
      have h2 : p.2.size ≤ max q.1.curCnt.size q.2.length.size + 1 :=
        (Nat.size_le_size hb).trans (Nat.size_add_le_max q.1.curCnt q.2.length)
      have hq2 : q.2.length.size ≤ (q.2.length + 1).size := Nat.size_le_size (Nat.le_succ _)
      dsimp only [lMaxSt]; omega
    exact (length_encList_le (encProd encNat encNat) (goFn q) hitem).trans
      (Nat.mul_le_mul (hba.trans (Nat.le_succ _)) (by omega))
  obtain ⟨df, hsf⟩ := ComputableInO.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_runLenNext computableInPolyTime_runLenEmit hgo_emit
    (lMax := lMaxSt) (B := fun q => (q.2.length + 1) * (lMaxSt q + 1)) 1
    (fun q j hj => (hstate_le q j hj).trans (by omega))
    (fun q j hj => by
      have h := le_listMax (f := fun o => (encOption encDomPoint o).length) (List.getElem_mem hj)
      dsimp only [lMaxSt]; omega)
    ⟨8, fun q => (hout_le q).trans (by nlinarith)⟩
  obtain ⟨D, _, hD⟩ := computableInO_appendNoneStreamFold encRunLenState (encProd encNat encNat)
    (⟨false, 0, 0⟩ : RunLenState) (C := 150) (by decide) hsf fun pts => by
      dsimp only [lMaxSt]
      have hopt := listMax_appendNone_le pts
      have hsz := size_appendNone_le pts
      have hst0 : (encRunLenState ⟨false, 0, 0⟩).length ≤ 10 := by decide
      omega
  exact ⟨D, hD.of_enc_eq fun _ => rfl⟩

private theorem computableInO_runSplitStream :
    ∃ d, ComputableInO (fun q : List ℤ × List (Sum ℕ DomPoint) => runSplitStream q.1 q.2)
      (encProd (encList encIntBin) (encList (encSum encNat encDomPoint))) (encList encDomPoint)
      (fun q => (q.2.length + 1) *
        ((encList encIntBin q.1).length +
          listMax (fun x => (encSum encNat encDomPoint x).length) q.2 +
          Nat.size (q.2.length + 1) + 1) ^ d)
      (fun q => (q.2.length + 1) *
        ((encList encIntBin q.1).length +
          listMax (fun x => (encSum encNat encDomPoint x).length) q.2 +
          Nat.size (q.2.length + 1) + 1) ^ d) := by
  let encS := encProd (encList encIntBin) encSplitState
  let encI := encSum encNat encDomPoint
  let encIn := encProd (encList encIntBin) (encList encI)
  let encSS := encStateStream encS encI
  have hprep : ComputableInO
      (fun q : List ℤ × List (Sum ℕ DomPoint) => ((q.1, (⟨0, 0⟩ : SplitState)), q.2))
      encIn encSS (fun q => (encIn q).length) (fun q => (encIn q).length) := by
    have h := ((ComputableInO.fst (encList encIntBin) (encList encI)).prod
      (ComputableInO.constZero (encMid := encSplitState) (⟨0, 0⟩ : SplitState))).prod
      (ComputableInO.snd (encList encIntBin) (encList encI))
    exact h.weaken ⟨4, fun _ => by dsimp only [encIn]; omega⟩ ⟨4, fun _ =>
      by dsimp only [encIn]; omega⟩
  let goFn (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) : List DomPoint :=
    runSplitStream.go q.1.1 q.1.2 q.2
  have hgo_emit (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) :
      encList encDomPoint (goFn q) =
        streamEmit (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2))
          (fun r => encList encDomPoint (splitEmit r.1.1 r.1.2 r.2)) q.1 q.2 := by
    rcases q with ⟨⟨tw, st⟩, xs⟩
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih => simp only [goFn, runSplitStream.go, encList_append, streamEmit, ih]
  let lMaxS (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) : ℕ :=
    10 * ((encS q.1).length + listMax (fun x => (encI x).length) q.2 +
      Nat.size (q.2.length + 1) + 1)
  have hstate_le (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) (j : ℕ) (_ : j ≤ q.2.length) :
      (encS (streamState q.1
        (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2))
        q.2 j)).length ≤ lMaxS q := by
    have hfold : ∀ (xs : List (Sum ℕ DomPoint)) (tw : List ℤ) (st : SplitState),
        (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).1 = tw ∧
        (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).2.curLen.size ≤
          max st.curLen.size (listMax (fun x => (encI x).length) xs) ∧
        (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).2.pos ≤ st.pos + xs.length := by
      intro xs; induction xs with
      | nil => intro tw st; exact ⟨rfl, le_max_left _ _, Nat.le_add_right _ _⟩
      | cons x xs ih =>
        intro tw st; rw [List.foldl_cons, List.length_cons]
        cases x with
        | inl len =>
          dsimp only [splitNext]
          obtain ⟨h1a, h1b, h1c⟩ := ih tw ⟨len, 0⟩
          dsimp only at h1b h1c
          have hlen_sz : len.size ≤ (encI (.inl len)).length := by
            simp only [encI, encSum_inl, List.length_cons, encNat_apply,
              Nat.size_eq_bits_len]; omega
          refine ⟨h1a, h1b.trans ?_, h1c.trans (by omega)⟩
          simp only [listMax, List.map_cons, List.foldr_cons]
          exact max_le (hlen_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
            ((le_max_right _ _).trans (le_max_right _ _))
        | inr p =>
          dsimp only [splitNext]
          obtain ⟨h1a, h1b, h1c⟩ := ih tw ⟨st.curLen, st.pos + 1⟩
          dsimp only at h1b h1c
          refine ⟨h1a, h1b.trans ?_, h1c.trans (by omega)⟩
          simp only [listMax, List.map_cons, List.foldr_cons]
          exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨h1a, h1b, h1c⟩ := hfold (q.2.take j) q.1.1 q.1.2
    have htk_max : listMax (fun x => (encI x).length) (q.2.take j) ≤
        listMax (fun x => (encI x).length) q.2 :=
      listMax_le fun x hx => le_listMax (f := fun x => (encI x).length) (List.mem_of_mem_take hx)
    have htw_le : (encList encIntBin q.1.1).length ≤ (encS q.1).length := by
      dsimp only [encS]; rw [length_encProd]; omega
    have hcl_le : q.1.2.curLen.size ≤ (encS q.1).length := by
      have h0 := encSplitState_curLen_length_le q.1.2
      simp only [encNat_apply, Nat.size_eq_bits_len] at h0
      dsimp only [encS]; rw [length_encProd]; omega
    have hpos_le : q.1.2.pos.size ≤ (encS q.1).length := by
      have h0 := encSplitState_pos_length_le q.1.2
      simp only [encNat_apply, Nat.size_eq_bits_len] at h0
      dsimp only [encS]; rw [length_encProd]; omega
    set s := streamState q.1
      (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2)) q.2 j
    have hs_eq : s = (q.2.take j).foldl (fun p x => (p.1, splitNext p.2 x)) (q.1.1, q.1.2) := rfl
    have htk_len : (q.2.take j).length ≤ q.2.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hpos_sz : s.2.pos.size ≤ (encS q.1).length + Nat.size (q.2.length + 1) + 1 := by
      have hle : s.2.pos ≤ q.1.2.pos + q.2.length := (hs_eq ▸ h1c).trans (by omega)
      have ha : s.2.pos.size ≤ max q.1.2.pos.size q.2.length.size + 1 :=
        (Nat.size_le_size hle).trans (Nat.size_add_le_max q.1.2.pos q.2.length)
      have hq2 : q.2.length.size ≤ (q.2.length + 1).size := Nat.size_le_size (Nat.le_succ _)
      omega
    have hst_len : (encSplitState s.2).length = 2 * s.2.curLen.size + 1 + s.2.pos.size := by
      simp only [encSplitState_apply, encSplitStateFields, length_encProd, encNat_apply,
        Nat.size_eq_bits_len]
    have hcl_s : s.2.curLen.size ≤ max q.1.2.curLen.size (listMax (fun x =>
      (encI x).length) (q.2.take j)) :=
      hs_eq ▸ h1b
    dsimp only [encS, lMaxS]; rw [length_encProd, hs_eq, h1a, ← hs_eq, hst_len]
    dsimp only [encS] at htw_le hcl_le hpos_sz; omega
  have hout_le (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) :
      (encList encDomPoint (goFn q)).length ≤ (q.2.length + 1) * (100 * lMaxS q + 200) := by
    have hitem_emit (tw : List ℤ) (st : SplitState) (x : Sum ℕ DomPoint) :
        (splitEmit tw st x).length ≤ 2 ∧
        ∀ p ∈ splitEmit tw st x, (encDomPoint p).length ≤
          2 * (encList encIntBin tw).length + 6 * (encI x).length + 30 := by
      cases x with
      | inl _ => simp [splitEmit]
      | inr pt =>
        have hpt_enc : (encDomPoint pt).length ≤ (encI (.inr pt)).length := by
          simp only [encI, encSum_inr, List.length_cons]; omega
        have hsub_pt : pt.subId.size ≤ (encDomPoint pt).length := subId_size_le_encDomPoint pt
        have hacc_pt : pt.acc.natAbs.size + 1 ≤ (encDomPoint pt).length := by
          have := encDomPoint_acc_length_le pt; rw [length_encIntBin] at this; exact this
        have hcs_pt : (encList encIntBin pt.coords).length ≤ (encDomPoint pt).length :=
          encDomPoint_coords_length_le pt
        have htl_le : (encList encIntBin pt.coords.tail).length ≤
          (encList encIntBin pt.coords).length := by
          cases pt.coords with
          | nil => simp
          | cons a t => rw [List.tail_cons, encList_cons, List.length_append]; omega
        have h4s (c : ℕ) (hc : c ≤ 3) : (4 * pt.subId + c).size ≤ pt.subId.size + 4 := by
          have h1 : (4 * pt.subId + c).size ≤ max (4 * pt.subId).size c.size + 1 :=
            Nat.size_add_le_max (4 * pt.subId) c
          have h2 := Nat.size_mul_le 4 pt.subId
          have h4 : (4 : ℕ).size = 3 := by decide
          have hc3 : c.size ≤ 2 := (Nat.size_le_size hc).trans (by decide)
          omega
        have hrec_bound (s' : ℕ) (r' : Bool) (cs' : List ℤ) (a' : ℤ)
            (hs' : s'.size ≤ pt.subId.size + 4)
            (hcs' : (encList encIntBin cs').length ≤ (encDomPoint pt).length)
            (ha' : a'.natAbs.size + 1 ≤
              (encList encIntBin tw).length + (encDomPoint pt).length + 2) :
            (encDomPoint ⟨s', r', cs', a'⟩).length ≤
              2 * (encList encIntBin tw).length + 6 * (encI (.inr pt)).length + 30 := by
          have hrec : (encDomPoint ⟨s', r', cs', a'⟩).length =
              2 * s'.size + 1 + (2 * (encBool r').length + 1 +
                (2 * (encList encIntBin cs').length + 1 + (a'.natAbs.size + 1))) := by
            simp only [encDomPoint_apply, encDomPointFields, length_encProd, encNat_apply,
              Nat.size_eq_bits_len, length_encIntBin]
          have hb := encBool_length_le_two r'
          omega
        have hwj_sz (k : ℕ) : (tw.getD k 0).natAbs.size + 1 ≤ (encList encIntBin tw).length + 1 :=
          by
          rw [List.getD_eq_getElem?_getD]
          cases h : tw[k]? with
          | none => simp
          | some w =>
            have hw := length_le_encList_of_mem encIntBin (List.mem_of_getElem? h)
            rw [length_encIntBin] at hw; simp only [Option.getD_some]; omega
        dsimp only [splitEmit]
        cases hc : pt.coords with
        | nil =>
          refine ⟨by simp, fun p hp => ?_⟩
          simp only [List.mem_singleton] at hp; rw [hp]
          exact hrec_bound _ _ _ _ (by simpa using h4s 0 (by decide)) (by simp) (by omega)
        | cons a rest =>
          have hcs_cons : (encList encIntBin (a :: rest)).length ≤ (encDomPoint pt).length := by
            rw [← hc]; exact hcs_pt
          have hrest_le : (encList encIntBin rest).length ≤ (encDomPoint pt).length := by
            have := htl_le; rw [hc, List.tail_cons] at this; exact this.trans hcs_cons
          split_ifs
          · simp
          · refine ⟨by simp, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hrec_bound _ _ _ _ (by simpa using h4s 0 (by decide)) hcs_cons (by omega)
            · exact hrec_bound _ _ _ _ (h4s 3 (by decide)) hrest_le (by omega)
          · refine ⟨by simp, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hrec_bound _ _ _ _ (by simpa using h4s 0 (by decide)) hcs_cons (by omega)
            · exact hrec_bound _ _ _ _ (h4s 2 (by decide)) hrest_le (by omega)
          · refine ⟨by simp, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hrec_bound _ _ _ _ (h4s 1 (by decide)) hcs_cons (by omega)
            · have ha_add : (pt.acc + tw.getD rest.length 0).natAbs.size ≤
                  max pt.acc.natAbs.size (tw.getD rest.length 0).natAbs.size + 1 :=
                Int.size_natAbs_add_le pt.acc (tw.getD rest.length 0)
              have hw := hwj_sz rest.length
              exact hrec_bound _ _ _ _ (h4s 2 (by decide)) hrest_le (by omega)
          · refine ⟨by simp, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hrec_bound _ _ _ _ (h4s 1 (by decide)) hcs_cons (by omega)
            · exact hrec_bound _ _ _ _ (h4s 3 (by decide)) hrest_le (by omega)
    have hgo_b : ∀ (xs : List (Sum ℕ DomPoint)) (st : SplitState),
        (∀ y ∈ xs, (encI y).length ≤ listMax (fun z => (encI z).length) q.2) →
        (runSplitStream.go q.1.1 st xs).length ≤ 2 * xs.length ∧
        ∀ p ∈ runSplitStream.go q.1.1 st xs, (encDomPoint p).length ≤ 6 * lMaxS q + 30 := by
      intro xs; induction xs with
      | nil => intro st _; simp [runSplitStream.go]
      | cons x xs ih =>
        intro st hxs
        rw [runSplitStream.go, List.length_append, List.length_cons]
        obtain ⟨h1a, h1b⟩ := hitem_emit q.1.1 st x
        obtain ⟨h2a, h2b⟩ := ih (splitNext st x) fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        refine ⟨by omega, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · have hx_max := hxs x (List.mem_cons_self ..)
          have htw_le : (encList encIntBin q.1.1).length ≤ (encS q.1).length := by
            dsimp only [encS]; rw [length_encProd]; omega
          have hp_len := h1b p hp1
          dsimp only [lMaxS]; omega
        · exact h2b p hp2
    obtain ⟨hba, hbb⟩ := hgo_b q.2 q.1.2 fun y hy => le_listMax (f := fun z => (encI z).length) hy
    exact (length_encList_le encDomPoint (goFn q) hbb).trans (by nlinarith)
  obtain ⟨df, hsf⟩ := ComputableInO.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_splitNextPair computableInPolyTime_splitEmitPair hgo_emit
    (lMax := lMaxS) (B := fun q => (q.2.length + 1) * (lMaxS q + 1)) 1
    (fun q j hj => (hstate_le q j hj).trans (by omega))
    (fun q j hj => by
      have h := le_listMax (f := fun x => (encI x).length) (List.getElem_mem hj)
      dsimp only [encI, lMaxS] at h ⊢; omega)
    ⟨300, fun q => (hout_le q).trans (by nlinarith)⟩
  let D := max df 2
  have hcomp := (hsf.comp hprep).of_enc_eq fun _ => rfl
  refine ⟨D, hcomp.weaken ⟨200 * 120 ^ D + 200, fun q => ?_⟩ ⟨200 * 120 ^ D + 200, fun q => ?_⟩⟩
  all_goals
    set M := (encList encIntBin q.1).length + listMax (fun x => (encI x).length) q.2 +
      Nat.size (q.2.length + 1) + 1
    set U := (q.2.length + 1) * M ^ D
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hlmax_le : lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1 ≤ 120 * M := by
      dsimp only [lMaxS, encS]; rw [length_encProd]
      have hst0 : (encSplitState ⟨0, 0⟩).length ≤ 6 := by decide
      dsimp only [M]; omega
    have hpow_lmax : (lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1) ^ df ≤ 120 ^ D * M ^ D := by
      calc _ ≤ (120 * M) ^ df := Nat.pow_le_pow_left hlmax_le df
        _ = 120 ^ df * M ^ df := Nat.mul_pow _ _ _
        _ ≤ 120 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
            (Nat.pow_le_pow_right hM1 (le_max_left _ _))
    have hpow_1 : M ≤ M ^ D := Nat.le_self_pow (by dsimp only [D]; omega) M
    have hl := length_encList_le encI q.2 fun x hx =>
      le_listMax (f := fun y => (encI y).length) hx
    have h1 : q.2.length * (2 * listMax (fun x => (encI x).length) q.2 + 1) ≤ 3 * U := by
      calc _ ≤ (q.2.length + 1) * (3 * M ^ D) :=
        Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [M] at hpow_1 ⊢; omega)
        _ = 3 * U := by dsimp only [U]; ring
    have h2 : (encList encIntBin q.1).length ≤ U :=
      (by dsimp only [M]; omega : (encList encIntBin q.1).length ≤ M).trans
        (hpow_1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have h3 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hM1)
    have hlen_in : (encIn q).length ≤ 6 * U := by
      dsimp only [encIn]; rw [length_encProd]; omega
    have hlen_ss : (encSS ((q.1, ⟨0, 0⟩), q.2)).length ≤ 25 * U := by
      dsimp only [encSS, encStateStream, encS]; rw [length_encProd, length_encProd]
      have hst0 : (encSplitState ⟨0, 0⟩).length ≤ 6 := by decide
      dsimp only at hl ⊢; omega
    have hmul_df : (q.2.length + 1) * (lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1) ^ df ≤ 120 ^ D * U := by
      calc _ ≤ (q.2.length + 1) * (120 ^ D * M ^ D) := Nat.mul_le_mul_left _ hpow_lmax
        _ = 120 ^ D * U := by dsimp only [U]; ring
    have hmul_sp : (lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1) ^ df ≤ 120 ^ D * U :=
      hpow_lmax.trans (Nat.mul_le_mul_left (120 ^ D) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hmul_B : (q.2.length + 1) * (lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1) ≤ 120 * U := by
      calc _ ≤ (q.2.length + 1) * (120 * M ^ D) :=
            Nat.mul_le_mul_left _ (hlmax_le.trans (Nat.mul_le_mul_left 120 hpow_1))
        _ = 120 * U := by dsimp only [U]; ring
    have htot : (200 * 120 ^ D + 200) * (U + 1) =
        200 * (120 ^ D * U) + 200 * U + (200 * 120 ^ D + 200) := by ring
    dsimp only [Function.comp_apply, encIn, encSS, encStateStream, encS, encI, U,
      M] at hlen_in hlen_ss
    dsimp only [Function.comp_apply, encIn, encSS, encStateStream, encStreamInput, encS, encI, U,
      M] at hmul_df hmul_sp hmul_B htot ⊢
    rw [htot]; omega

/-- Stages 1–2 of `bentleyPass`: sort `pts` by `(subId, headCoord, isRed)` via `radixSortLSB`. -/
private def bentleySorted (par : DomPassParams) (pts : List DomPoint) : List DomPoint :=
  (radixSortLSB (1 + par.bCoord + par.bSub) (pts.map fun p => (domSortKey par p, p))).map Prod.snd

private theorem computableInO_bentleySorted :
    ∃ d, ComputableInO (fun q : DomPassParams × List DomPoint => bentleySorted q.1 q.2)
      (encProd encDomPassParams (encList encDomPoint)) (encList encDomPoint)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d) := by
  let encIn := encProd encDomPassParams (encList encDomPoint)
  let encKD := encProd encBits encDomPoint
  have hbSub_le (par : DomPassParams) : par.bSub ≤ (encDomPassParams par).length := by
    have h := encDomPassParams_bSub_length_le par
    simpa only [encUnary_apply, List.length_replicate] using h
  have hbCoord_le (par : DomPassParams) : par.bCoord ≤ (encDomPassParams par).length := by
    have h := encDomPassParams_bCoord_length_le par
    simpa only [encUnary_apply, List.length_replicate] using h
  have hlen_in (q : DomPassParams × List DomPoint) :
      (encIn q).length ≤ 6 * (q.2.length + 1) * passScale q.1 q.2 := by
    dsimp only [encIn]; rw [length_encProd]
    have hl := length_encList_le encDomPoint q.2 fun p hp =>
      le_listMax (f := fun r => (encDomPoint r).length) hp
    dsimp only [passScale]; nlinarith
  obtain ⟨d1, hkeyed⟩ := computableInO_streamMapWith
    (fun q : DomPassParams × DomPoint => (domSortKey q.1 q.2, q.2))
    computableInPolyTime_domSortKeyItem
  have hkeyed_item (q : DomPassParams × List DomPoint) :
      ∀ x ∈ q.2.map (fun p => (domSortKey q.1 p, p)), (encKD x).length ≤ 8 * passScale q.1 q.2 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    dsimp only [encKD]; rw [length_encProd]
    have hklen : (encBits (domSortKey q.1 p)).length = 1 + q.1.bCoord + q.1.bSub := by
      simp only [encBits_apply, domSortKey, List.length_cons, List.length_append, length_lowBits]
      omega
    have hp_le := le_listMax (f := fun r => (encDomPoint r).length) hp
    have h1 := hbSub_le q.1; have h2 := hbCoord_le q.1
    dsimp only [passScale]; omega
  have hb1_par : ComputableInPolyTime
      (fun par : DomPassParams => 1 + par.bCoord + par.bSub) encDomPassParams encNat :=
    unary_to_binary.comp (unary_add' (unary_add' (const 1)
      (encDomPassParams_bCoord_polyTime id')) (encDomPassParams_bSub_polyTime id'))
  obtain ⟨db1', eb1', hdb1'⟩ := hb1_par.exists_degree
  have hb1_fast : ComputableInO
      (fun q : DomPassParams × List DomPoint => 1 + q.1.bCoord + q.1.bSub) encIn encNat
      (fun q => (encIn q).length + ((encDomPassParams q.1).length + 1) ^ db1')
      (fun q => (encIn q).length + ((encDomPassParams q.1).length + 1) ^ db1') :=
    (hdb1'.inO.comp (ComputableInO.fst encDomPassParams (encList encDomPoint))).weaken
      ⟨2, fun _ => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
      ⟨2, fun _ => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
  obtain ⟨dr1, hrad1⟩ := computableInO_radixSortLSB hb1_fast hkeyed
    (M := fun q => 8 * passScale q.1 q.2) hkeyed_item
  obtain ⟨dsnd1, hsnd1⟩ :=
    ComputableInO.streamMap (f := (Prod.snd : List Bool × DomPoint → DomPoint))
      (ComputableInPolyTime.snd encBits encDomPoint)
  let D2 := d1 + db1' + eb1' + dr1 + dsnd1 + 4
  have h := (hsnd1.comp hrad1).of_enc_eq fun _ => rfl
  refine ⟨D2, h.weaken ⟨50 * 12 ^ D2 + 50, fun q => ?_⟩ ⟨50 * 12 ^ D2 + 50, fun q => ?_⟩⟩
  all_goals
    set M := passScale q.1 q.2
    set U := (q.2.length + 1) * M ^ D2
    have hM1 : 1 ≤ M := by dsimp only [M, passScale]; omega
    have hM_le (k : ℕ) (hk : k ≤ D2) : M ^ k ≤ M ^ D2 := Nat.pow_le_pow_right hM1 hk
    have hlen_q := hlen_in q
    have hb1_le : 1 + q.1.bCoord + q.1.bSub + 1 ≤ 3 * M := by
      have := hbSub_le q.1; have := hbCoord_le q.1; dsimp only [M, passScale]; omega
    have hnb1 : (encNat (1 + q.1.bCoord + q.1.bSub)).length ≤ 3 * M :=
      (length_encNat_le_self _).trans (by omega)
    have hpar_le : (encDomPassParams q.1).length + 1 ≤ M := by dsimp only [M, passScale]; omega
    have hkey_max : listMax (fun a => (encKD a).length)
        (radixSortLSB (1 + q.1.bCoord + q.1.bSub) (q.2.map fun p => (domSortKey q.1 p, p))) ≤
        8 * M :=
      listMax_le fun x hx => hkeyed_item q x ((perm_radixSortLSB _ _).subset hx)
    have hkey_len : (radixSortLSB (1 + q.1.bCoord + q.1.bSub)
        (q.2.map fun p => (domSortKey q.1 p, p))).length = q.2.length := by
      rw [(perm_radixSortLSB _ _).length_eq, List.length_map]
    have hrad_enc : (encList encKD (radixSortLSB (1 + q.1.bCoord + q.1.bSub)
        (q.2.map fun p => (domSortKey q.1 p, p)))).length ≤ q.2.length * (16 * M + 1) := by
      have h1 := length_encList_le encKD (radixSortLSB (1 + q.1.bCoord + q.1.bSub)
        (q.2.map fun p => (domSortKey q.1 p, p))) (b := 8 * M) fun x hx =>
          hkeyed_item q x ((perm_radixSortLSB _ _).subset hx)
      rw [hkey_len] at h1; exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    have hpow_dr1 : ((encNat (1 + q.1.bCoord + q.1.bSub)).length + 8 * M + 1) ^ dr1 ≤
        12 ^ D2 * M ^ dr1 := by
      calc _ ≤ (12 * M) ^ dr1 := Nat.pow_le_pow_left (by omega) dr1
        _ = 12 ^ dr1 * M ^ dr1 := Nat.mul_pow _ _ _
        _ ≤ 12 ^ D2 * M ^ dr1 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp only [D2]; omega))
    have hpow_ds1 : (listMax (fun a => (encKD a).length)
          (radixSortLSB (1 + q.1.bCoord + q.1.bSub)
            (q.2.map fun p => (domSortKey q.1 p, p))) + 1) ^ dsnd1 ≤
        12 ^ D2 * M ^ D2 := by
      calc _ ≤ (9 * M) ^ dsnd1 := Nat.pow_le_pow_left (by omega) dsnd1
        _ = 9 ^ dsnd1 * M ^ dsnd1 := Nat.mul_pow _ _ _
        _ ≤ 12 ^ D2 * M ^ D2 := Nat.mul_le_mul
            ((Nat.pow_le_pow_left (by decide : 9 ≤ 12) dsnd1).trans
              (Nat.pow_le_pow_right (by decide) (by dsimp only [D2]; omega)))
            (hM_le dsnd1 (by dsimp only [D2]; omega))
    have hp_d1 : ((encDomPassParams q.1).length +
        listMax (fun p => (encDomPoint p).length) q.2 + 1) ^ d1 ≤ M ^ D2 :=
      (Nat.pow_le_pow_left (by dsimp only [M, passScale]; omega) d1).trans
        (hM_le d1 (by dsimp only [D2]; omega))
    have hp_1 : M ≤ M ^ D2 := by simpa using hM_le 1 (by dsimp only [D2]; omega)
    have hmd_rad : (1 + q.1.bCoord + q.1.bSub + 1) *
        (((q.2.map fun p => (domSortKey q.1 p, p)).length + 1) *
          ((encNat (1 + q.1.bCoord + q.1.bSub)).length + 8 * M + 1) ^ dr1 + 1) ≤
        6 * (12 ^ D2 * U) := by
      rw [List.length_map]
      have hm_pow : M * M ^ dr1 ≤ M ^ D2 := by
        rw [← pow_succ']; exact hM_le (dr1 + 1) (by dsimp only [D2]; omega)
      have hpos : 1 ≤ 12 ^ D2 * ((q.2.length + 1) * M ^ dr1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hM1))
      have hin : (q.2.length + 1) * ((encNat (1 + q.1.bCoord + q.1.bSub)).length + 8 * M +
        1) ^ dr1 + 1 ≤
          2 * (12 ^ D2 * ((q.2.length + 1) * M ^ dr1)) := by
        calc _ ≤ (q.2.length + 1) * (12 ^ D2 * M ^ dr1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow_dr1) 1
          _ = 12 ^ D2 * ((q.2.length + 1) * M ^ dr1) + 1 := by ring
          _ ≤ 2 * (12 ^ D2 * ((q.2.length + 1) * M ^ dr1)) := by omega
      calc _ ≤ (3 * M) * (2 * (12 ^ D2 * ((q.2.length + 1) * M ^ dr1))) := Nat.mul_le_mul hb1_le hin
        _ = 6 * (12 ^ D2 * ((q.2.length + 1) * (M * M ^ dr1))) := by ring
        _ ≤ 6 * (12 ^ D2 * U) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm_pow))
    dsimp only [Function.comp_apply]
    rw [hkey_len]
    have hmd1 : (q.2.length + 1) * ((listMax (fun a => (encKD a).length)
          (radixSortLSB (1 + q.1.bCoord + q.1.bSub) (q.2.map fun p =>
            (domSortKey q.1 p, p))) + 1) ^ dsnd1) ≤
        12 ^ D2 * U := by
      calc _ ≤ (q.2.length + 1) * (12 ^ D2 * M ^ D2) := Nat.mul_le_mul_left _ hpow_ds1
        _ = 12 ^ D2 * U := by dsimp only [U]; ring
    have hmd2 : (q.2.length + 1) * ((encDomPassParams q.1).length +
          listMax (fun p => (encDomPoint p).length) q.2 + 1) ^ d1 ≤ U := Nat.mul_le_mul_left _ hp_d1
    have hmd3 : q.2.length * (16 * M + 1) ≤ 17 * U := by
      calc _ ≤ (q.2.length + 1) * (17 * M ^ D2) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 17 * U := by dsimp only [U]; ring
    have hmd4 : ((q.2.map fun p => (domSortKey q.1 p, p)).length + 1) * (8 * M + 1) ≤ 9 * U := by
      rw [List.length_map]
      calc _ ≤ (q.2.length + 1) * (9 * M ^ D2) := Nat.mul_le_mul_left _ (by omega)
        _ = 9 * U := by dsimp only [U]; ring
    have hmd5 : ((encNat (1 + q.1.bCoord + q.1.bSub)).length + 8 * M + 1) ^ dr1 ≤ 12 ^ D2 * U :=
      hpow_dr1.trans (Nat.mul_le_mul_left (12 ^ D2) ((hM_le dr1 (by dsimp only [D2]; omega)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    have hmd6 : ((encDomPassParams q.1).length + 1) ^ db1' ≤ U :=
      ((Nat.pow_le_pow_left hpar_le db1').trans (hM_le db1' (by dsimp only [D2]; omega))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hmd7 : ((encDomPassParams q.1).length + 1) ^ eb1' ≤ U :=
      ((Nat.pow_le_pow_left hpar_le eb1').trans (hM_le eb1' (by dsimp only [D2]; omega))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hmd8 : (encIn q).length ≤ 6 * U := by
      calc _ ≤ 6 * ((q.2.length + 1) * M) := by linarith
        _ ≤ 6 * U := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hp_1)
    have htot : (50 * 12 ^ D2 + 50) * (U + 1) =
        50 * (12 ^ D2 * U) + 50 * U + (50 * 12 ^ D2 + 50) := by ring
    dsimp only [encKD, encIn, M,
      U] at hrad_enc hmd1 hmd2 hmd3 hmd4 hmd5 hmd6 hmd7 hmd8 hmd_rad htot ⊢
    rw [htot]; omega

/-- Native `MultiTapeTM` complexity of one complete `bentleyPass`. -/
theorem computableInO_bentleyPass :
    ∃ d, ComputableInO (fun q : DomPassParams × List DomPoint => bentleyPass q.1 q.2)
      (encProd encDomPassParams (encList encDomPoint)) (encList encDomPoint)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d) := by
  let encIn := encProd encDomPassParams (encList encDomPoint)
  let encSI := encSum encNat encDomPoint
  let encKS := encProd encBits encSI
  have hbSub_le (par : DomPassParams) : par.bSub ≤ (encDomPassParams par).length := by
    have h := encDomPassParams_bSub_length_le par
    simpa only [encUnary_apply, List.length_replicate] using h
  have htw_le (par : DomPassParams) :
      (encList encIntBin par.topWeights).length ≤ (encDomPassParams par).length :=
    encDomPassParams_topWeights_length_le par
  have hlen_in (q : DomPassParams × List DomPoint) :
      (encIn q).length ≤ 6 * (q.2.length + 1) * passScale q.1 q.2 := by
    dsimp only [encIn]; rw [length_encProd]
    have hl := length_encList_le encDomPoint q.2 fun p hp =>
      le_listMax (f := fun r => (encDomPoint r).length) hp
    dsimp only [passScale]; nlinarith
  obtain ⟨D2, hsorted_inO⟩ := computableInO_bentleySorted
  have hsorted_perm (q : DomPassParams × List DomPoint) : (bentleySorted q.1 q.2).Perm q.2 := by
    have h := (perm_radixSortLSB (1 + q.1.bCoord + q.1.bSub)
      (q.2.map fun p => (domSortKey q.1 p, p))).map Prod.snd
    simpa only [bentleySorted, List.map_map, Function.comp_def, List.map_id'] using h
  have hsorted_len (q : DomPassParams × List DomPoint) : (bentleySorted q.1 q.2).length =
    q.2.length :=
    (hsorted_perm q).length_eq
  have hsorted_max (q : DomPassParams × List DomPoint) :
      listMax (fun p => (encDomPoint p).length) (bentleySorted q.1 q.2) ≤
        listMax (fun p => (encDomPoint p).length) q.2 :=
    listMax_le fun p hp => le_listMax (f :=
      fun r => (encDomPoint r).length) ((hsorted_perm q).subset hp)
  obtain ⟨drl, hrl⟩ := computableInO_computeRunLengths
  have hhdr_pt : ComputableInPolyTime
      (fun r : ℕ × (ℕ × ℕ) =>
        (false :: BitString.lowBits r.1 r.2.1, (Sum.inl r.2.2 : Sum ℕ DomPoint)))
      (encProd encUnary (encProd encNat encNat)) encKS :=
    (bitsCons (const false) (bitsLow (fst _ _) ((fst encNat encNat).comp (snd _ _)))).prod
      ((sumInl encNat encDomPoint).comp ((snd encNat encNat).comp (snd _ _)))
  have hpt_pt : ComputableInPolyTime
      (fun r : ℕ × DomPoint =>
        (true :: BitString.lowBits r.1 r.2.subId, (Sum.inr r.2 : Sum ℕ DomPoint)))
      (encProd encUnary encDomPoint) encKS :=
    (bitsCons (const true) (bitsLow (fst _ _) (encDomPoint_subId_polyTime (snd _ _)))).prod
      ((sumInr encNat encDomPoint).comp (snd _ _))
  obtain ⟨dhdr, hhdr_map⟩ := computableInO_streamMapWith _ hhdr_pt
  obtain ⟨dpt, hpt_map⟩ := computableInO_streamMapWith _ hpt_pt
  have hbSub_inO : ComputableInO (fun q : DomPassParams × List DomPoint => q.1.bSub) encIn encUnary
      (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    (encDomPassParams_bSub_inO.comp (ComputableInO.fst encDomPassParams (encList
      encDomPoint))).weaken
      ⟨4, fun q => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
      ⟨4, fun q => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
  have hrls_inO := hrl.comp hsorted_inO
  have hhdr_inO := hhdr_map.comp (hbSub_inO.prod hrls_inO)
  have hpt_inO := hpt_map.comp (hbSub_inO.prod hsorted_inO)
  have hitems_inO := ComputableInO.listAppend' hhdr_inO hpt_inO
  have hb2_par : ComputableInPolyTime (fun par : DomPassParams => 1 + par.bSub)
      encDomPassParams encNat :=
    unary_to_binary.comp (unary_add' (const 1) (encDomPassParams_bSub_polyTime id'))
  obtain ⟨db2', eb2', hdb2'⟩ := hb2_par.exists_degree
  have hb2_fast : ComputableInO (fun q : DomPassParams × List DomPoint => 1 + q.1.bSub) encIn encNat
      (fun q => (encIn q).length + ((encDomPassParams q.1).length + 1) ^ db2')
      (fun q => (encIn q).length + ((encDomPassParams q.1).length + 1) ^ db2') :=
    (hdb2'.inO.comp (ComputableInO.fst encDomPassParams (encList encDomPoint))).weaken
      ⟨2, fun _ => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
      ⟨2, fun _ => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
  have hitem_bound (q : DomPassParams × List DomPoint) :
      ∀ x ∈ ((computeRunLengths (bentleySorted q.1 q.2)).map fun r =>
          (false :: BitString.lowBits q.1.bSub r.1, Sum.inl r.2)) ++
        ((bentleySorted q.1 q.2).map fun p =>
          (true :: BitString.lowBits q.1.bSub p.subId, Sum.inr p)),
        (encKS x).length ≤ 10 * passScale q.1 q.2 := by
    intro x hx
    dsimp only [encKS]; rw [length_encProd]
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      have hrb := (computeRunLengths_bounds (bentleySorted q.1 q.2)).2 r hr
      rw [hsorted_len q] at hrb
      have hkl : (encBits (false :: BitString.lowBits q.1.bSub r.1)).length = q.1.bSub + 1 := by
        simp [length_lowBits]
      have hvl : (encSI (Sum.inl r.2)).length = r.2.size + 1 := by
        simp [encSI, encSum_inl, encNat_apply, Nat.size_eq_bits_len]
      have hr2 : r.2.size ≤ Nat.size (q.2.length + 1) := Nat.size_le_size hrb.2
      have hb := hbSub_le q.1
      dsimp only [passScale]; omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      have hkl : (encBits (true :: BitString.lowBits q.1.bSub p.subId)).length = q.1.bSub + 1 := by
        simp [length_lowBits]
      have hvl : (encSI (Sum.inr p)).length = (encDomPoint p).length + 1 := by
        simp [encSI, encSum_inr]
      have hp_le : (encDomPoint p).length ≤ listMax (fun r => (encDomPoint r).length) q.2 :=
        (le_listMax (f := fun r => (encDomPoint r).length) hp).trans (hsorted_max q)
      have hb := hbSub_le q.1
      dsimp only [passScale]; omega
  obtain ⟨dr2, hrad2⟩ := computableInO_radixSortLSB hb2_fast hitems_inO
    (M := fun q => 10 * passScale q.1 q.2) hitem_bound
  obtain ⟨dsnd2, hsnd2⟩ :=
    ComputableInO.streamMap (f := (Prod.snd : List Bool × Sum ℕ DomPoint → Sum ℕ DomPoint))
    (ComputableInPolyTime.snd encBits encSI)
  have hmerged_inO := hsnd2.comp hrad2
  obtain ⟨dsp, hsp⟩ := computableInO_runSplitStream
  have htw_inO : ComputableInO (fun q : DomPassParams × List DomPoint => q.1.topWeights)
      encIn (encList encIntBin) (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    (encDomPassParams_topWeights_inO.comp (ComputableInO.fst encDomPassParams (encList
      encDomPoint))).weaken
      ⟨4, fun q => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
      ⟨4, fun q => by dsimp only [Function.comp_apply, encIn]; rw [length_encProd]; omega⟩
  have hfull := (hsp.comp (htw_inO.prod hmerged_inO)).of_enc_eq fun q => rfl
  let D := D2 + drl + dhdr + dpt + db2' + eb2' + dr2 + dsnd2 + dsp + 6
  have hboth (q : DomPassParams × List DomPoint) :
      let M := passScale q.1 q.2
      let U := (q.2.length + 1) * M ^ D
      let items := ((computeRunLengths (bentleySorted q.1 q.2)).map fun r =>
          (false :: BitString.lowBits q.1.bSub r.1, Sum.inl r.2)) ++
        ((bentleySorted q.1 q.2).map fun p =>
          (true :: BitString.lowBits q.1.bSub p.subId, Sum.inr p))
      let rad := radixSortLSB (1 + q.1.bSub) items
      let merged := rad.map Prod.snd
      (encIn q).length ≤ 6 * U ∧
      (merged.length + 1) * ((encList encIntBin q.1.topWeights).length +
          listMax (fun x => (encSI x).length) merged + Nat.size (merged.length + 1) + 1) ^ dsp ≤
        3 * (20 ^ D * U) ∧
      (encList encKS rad).length ≤ 63 * U ∧
      (rad.length + 1) * (listMax (fun y => (encKS y).length) rad + 1) ^ dsnd2 ≤ 3 * (20 ^ D * U) ∧
      (1 + q.1.bSub + 1) * ((items.length + 1) * ((encNat (1 + q.1.bSub)).length + 10 * M +
        1) ^ dr2 + 1) ≤
        12 * (20 ^ D * U) ∧
      (items.length + 1) * (10 * M + 1) ≤ 33 * U ∧
      ((encNat (1 + q.1.bSub)).length + 10 * M + 1) ^ dr2 ≤ 20 ^ D * U ∧
      ((computeRunLengths (bentleySorted q.1 q.2)).length + 1) *
        ((encUnary q.1.bSub).length +
          listMax (fun r => (encProd encNat encNat r).length)
            (computeRunLengths (bentleySorted q.1 q.2)) + 1) ^ dhdr ≤ 2 * (20 ^ D * U) ∧
      ((bentleySorted q.1 q.2).length + 1) *
        ((encUnary q.1.bSub).length +
          listMax (fun p =>
            (encDomPoint p).length) (bentleySorted q.1 q.2) + 1) ^ dpt ≤ 20 ^ D * U ∧
      ((bentleySorted q.1 q.2).length + 1) *
        (listMax (fun p => (encDomPoint p).length) (bentleySorted q.1 q.2) +
          Nat.size ((bentleySorted q.1 q.2).length + 1) + 1) ^ drl ≤ U ∧
      (q.2.length + 1) * M ^ D2 ≤ U ∧
      (encProd encUnary (encList (encProd encNat encNat))
        (q.1.bSub, computeRunLengths (bentleySorted q.1 q.2))).length ≤ 25 * U ∧
      (encProd encUnary (encList encDomPoint) (q.1.bSub, bentleySorted q.1 q.2)).length ≤ 10 * U ∧
      ((encDomPassParams q.1).length + 1) ^ db2' ≤ U ∧
      ((encDomPassParams q.1).length + 1) ^ eb2' ≤ U := by
    intro M U items rad merged
    have hM1 : 1 ≤ M := by dsimp only [M, passScale]; omega
    have hM_le (k : ℕ) (hk : k ≤ D) : M ^ k ≤ M ^ D := Nat.pow_le_pow_right hM1 hk
    have hpow_1 : M ≤ M ^ D := by simpa using hM_le 1 (by dsimp only [D]; omega)
    have hlen_q := hlen_in q
    have hpar_le : (encDomPassParams q.1).length + 1 ≤ M := by dsimp only [M, passScale]; omega
    have hb2_le : 1 + q.1.bSub + 1 ≤ 3 * M := by
      have := hbSub_le q.1; dsimp only [M, passScale]; omega
    have hnb2 : (encNat (1 + q.1.bSub)).length ≤ 3 * M := (length_encNat_le_self _).trans (by omega)
    have hrls_b := computeRunLengths_bounds (bentleySorted q.1 q.2)
    rw [hsorted_len q] at hrls_b
    have hitems_len : items.length ≤ 2 * (q.2.length + 1) := by
      dsimp only [items]
      rw [List.length_append, List.length_map, List.length_map, hsorted_len q]; omega
    have hrad2_len : rad.length = items.length := (perm_radixSortLSB _ _).length_eq
    have hmerged_len : merged.length = items.length := by
      dsimp only [merged]; rw [List.length_map, hrad2_len]
    have hmerged_max : listMax (fun x => (encSI x).length) merged ≤ 10 * M := by
      refine listMax_le fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have h1 := hitem_bound q y ((perm_radixSortLSB _ _).subset hy)
      dsimp only [encKS] at h1; rw [length_encProd] at h1; omega
    have hrad2_max : listMax (fun y => (encKS y).length) rad ≤ 10 * M :=
      listMax_le fun y hy => hitem_bound q y ((perm_radixSortLSB _ _).subset hy)
    have hrls_max : listMax (fun r => (encProd encNat encNat r).length)
        (computeRunLengths (bentleySorted q.1 q.2)) ≤ 4 * M := by
      refine listMax_le fun r hr => ?_
      have hr' := hrls_b.2 r hr
      rw [length_encProd]; simp only [encNat_apply, Nat.size_eq_bits_len]
      have h1 : r.1.size ≤ listMax (fun p => (encDomPoint p).length) (bentleySorted q.1 q.2) :=
        (Nat.size_le_size hr'.1).trans (listMax_subId_size_le (bentleySorted q.1 q.2))
      have h2 := hsorted_max q
      have h3 : r.2.size ≤ Nat.size (q.2.length + 1) := Nat.size_le_size hr'.2
      dsimp only [M, passScale]; omega
    have hsz_items : Nat.size (items.length + 1) ≤ Nat.size (q.2.length + 1) + 3 := by
      have h1 : items.length + 1 ≤ 4 * (q.2.length + 1) := by omega
      have h2 := (Nat.size_le_size h1).trans (Nat.size_mul_le 4 (q.2.length + 1))
      have h4 : (4 : ℕ).size = 3 := by decide
      omega
    have hscale_pow (c k : ℕ) (hc : c ≤ 20) (hk : k + 2 ≤ D) :
        (c * M) ^ k ≤ 20 ^ D * M ^ (D - 2) := by
      calc (c * M) ^ k = c ^ k * M ^ k := Nat.mul_pow _ _ _
        _ ≤ 20 ^ D * M ^ (D - 2) :=
          Nat.mul_le_mul ((Nat.pow_le_pow_left hc k).trans (Nat.pow_le_pow_right (by decide) (by
            omega)))
            (Nat.pow_le_pow_right hM1 (by omega))
    have hM_sub : M ^ (D - 2) ≤ M ^ D := hM_le (D - 2) (by omega)
    have hM_mul_sub : M * M ^ (D - 2) ≤ M ^ D := by
      rw [← pow_succ']; exact hM_le (D - 2 + 1) (by dsimp only [D]; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc (encIn q).length ≤ 6 * ((q.2.length + 1) * M) := by linarith
        _ ≤ 6 * U := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hpow_1)
    · rw [hmerged_len]
      have hbase : (encList encIntBin q.1.topWeights).length +
          listMax (fun x => (encSI x).length) merged + Nat.size (items.length + 1) + 1 ≤ 20 * M :=
            by
        have := htw_le q.1; dsimp only [M, passScale] at hmerged_max hsz_items ⊢; omega
      have hpow :=
        (Nat.pow_le_pow_left hbase dsp).trans (hscale_pow 20 dsp le_rfl (by dsimp only [D]; omega))
      calc (items.length + 1) * _ ≤ (3 * (q.2.length + 1)) * (20 ^ D * M ^ (D - 2)) :=
            Nat.mul_le_mul (by omega) hpow
        _ = 3 * (20 ^ D * ((q.2.length + 1) * M ^ (D - 2))) := by ring
        _ ≤ 3 * (20 ^ D * U) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_sub))
    · have h1 := length_encList_le encKS rad (b := 10 * M)
        fun y hy => hitem_bound q y ((perm_radixSortLSB _ _).subset hy)
      rw [hrad2_len] at h1
      calc _ ≤ (3 * (q.2.length + 1)) * (21 * M ^ D) :=
        h1.trans (Nat.mul_le_mul (by omega) (by omega))
        _ = 63 * U := by dsimp only [U]; ring
    · rw [hrad2_len]
      have hpow :=
        (Nat.pow_le_pow_left (by omega : listMax (fun y => (encKS y).length) rad + 1 ≤ 20 * M)
        dsnd2).trans (hscale_pow 20 dsnd2 le_rfl (by dsimp only [D]; omega))
      calc (items.length + 1) * _ ≤ (3 * (q.2.length + 1)) * (20 ^ D * M ^ (D - 2)) :=
            Nat.mul_le_mul (by omega) hpow
        _ = 3 * (20 ^ D * ((q.2.length + 1) * M ^ (D - 2))) := by ring
        _ ≤ 3 * (20 ^ D * U) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_sub))
    · have hpow := (Nat.pow_le_pow_left (by omega : (encNat (1 + q.1.bSub)).length + 10 * M + 1 ≤
          20 * M) dr2).trans (hscale_pow 20 dr2 le_rfl (by dsimp only [D]; omega))
      have hpos : 1 ≤ 20 ^ D * ((q.2.length + 1) * M ^ (D - 2)) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hM1))
      have hin : (items.length + 1) * ((encNat (1 + q.1.bSub)).length + 10 * M + 1) ^ dr2 + 1 ≤
          4 * 20 ^ D * ((q.2.length + 1) * M ^ (D - 2)) := by
        calc (items.length + 1) * _ + 1
            ≤ (3 * (q.2.length + 1)) * (20 ^ D * M ^ (D - 2)) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul (by omega) hpow) 1
          _ = 3 * (20 ^ D * ((q.2.length + 1) * M ^ (D - 2))) + 1 := by ring
          _ ≤ 4 * 20 ^ D * ((q.2.length + 1) * M ^ (D - 2)) := by linarith
      calc (1 + q.1.bSub + 1) * _ ≤ (3 * M) * (4 * 20 ^ D * ((q.2.length + 1) * M ^ (D - 2))) :=
            Nat.mul_le_mul hb2_le hin
        _ = 12 * (20 ^ D * ((q.2.length + 1) * (M * M ^ (D - 2)))) := by ring
        _ ≤ 12 * (20 ^ D * U) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_mul_sub))
    · calc _ ≤ (3 * (q.2.length + 1)) * (11 * M ^ D) := Nat.mul_le_mul (by omega) (by omega)
        _ = 33 * U := by dsimp only [U]; ring
    · have hpow := (Nat.pow_le_pow_left (by omega : (encNat (1 + q.1.bSub)).length + 10 * M + 1 ≤
          20 * M) dr2).trans (hscale_pow 20 dr2 le_rfl (by dsimp only [D]; omega))
      calc _ ≤ 20 ^ D * M ^ (D - 2) := hpow
        _ ≤ 20 ^ D * M ^ D := Nat.mul_le_mul_left _ hM_sub
        _ ≤ 20 ^ D * U := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · have hbase : (encUnary q.1.bSub).length +
          listMax (fun r => (encProd encNat encNat r).length)
            (computeRunLengths (bentleySorted q.1 q.2)) + 1 ≤ 20 * M := by
        simp only [encUnary_apply, List.length_replicate]; have := hbSub_le q.1
        dsimp only [M, passScale] at hrls_max ⊢; omega
      have hpow := (Nat.pow_le_pow_left hbase dhdr).trans
        (hscale_pow 20 dhdr le_rfl (by dsimp only [D]; omega))
      calc _ ≤ (2 * (q.2.length + 1)) * (20 ^ D * M ^ (D - 2)) := Nat.mul_le_mul (by omega) hpow
        _ = 2 * (20 ^ D * ((q.2.length + 1) * M ^ (D - 2))) := by ring
        _ ≤ 2 * (20 ^ D * U) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_sub))
    · rw [hsorted_len q]
      have hbase : (encUnary q.1.bSub).length +
          listMax (fun p => (encDomPoint p).length) (bentleySorted q.1 q.2) + 1 ≤ 20 * M := by
        simp only [encUnary_apply, List.length_replicate]
        have := hbSub_le q.1; have := hsorted_max q; dsimp only [M, passScale]; omega
      have hpow :=
        (Nat.pow_le_pow_left hbase dpt).trans (hscale_pow 20 dpt le_rfl (by dsimp only [D]; omega))
      calc _ ≤ (q.2.length + 1) * (20 ^ D * M ^ (D - 2)) := Nat.mul_le_mul_left _ hpow
        _ = 20 ^ D * ((q.2.length + 1) * M ^ (D - 2)) := by ring
        _ ≤ 20 ^ D * U := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_sub)
    · rw [hsorted_len q]
      have hbase : listMax (fun p => (encDomPoint p).length) (bentleySorted q.1 q.2) +
          Nat.size (q.2.length + 1) + 1 ≤ M := by
        have := hsorted_max q; dsimp only [M, passScale]; omega
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hbase drl).trans (hM_le drl (by dsimp only [D]; omega)))
    · exact Nat.mul_le_mul_left _ (hM_le D2 (by dsimp only [D]; omega))
    · rw [length_encProd]; simp only [encUnary_apply, List.length_replicate]
      have hl :=
        length_encList_le (encProd encNat encNat) (computeRunLengths (bentleySorted q.1 q.2))
        (b := 4 * M) fun r hr =>
          (le_listMax (f := fun r => (encProd encNat encNat r).length) hr).trans hrls_max
      have hb := hbSub_le q.1
      have h1 : (computeRunLengths (bentleySorted q.1 q.2)).length * (2 * (4 * M) + 1) ≤ 18 * U :=
        by
        calc _ ≤ (2 * (q.2.length + 1)) * (9 * M ^ D) := Nat.mul_le_mul (by omega) (by omega)
          _ = 18 * U := by dsimp only [U]; ring
      have h2 : q.1.bSub ≤ U :=
        (hb.trans (by dsimp only [M, passScale]; omega)).trans
          (hpow_1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have hpos : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hM1)
      omega
    · rw [length_encProd]; simp only [encUnary_apply, List.length_replicate]
      have hl := length_encList_le encDomPoint (bentleySorted q.1 q.2) (b := M) fun p hp =>
        ((le_listMax (f := fun r => (encDomPoint r).length) hp).trans (hsorted_max q)).trans
          (by dsimp only [M, passScale]; omega)
      rw [hsorted_len q] at hl
      have hb := hbSub_le q.1
      have h1 : q.2.length * (2 * M + 1) ≤ 3 * U := by
        calc _ ≤ (q.2.length + 1) * (3 * M ^ D) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
          _ = 3 * U := by dsimp only [U]; ring
      have h2 : q.1.bSub ≤ U :=
        (hb.trans (by dsimp only [M, passScale]; omega)).trans
          (hpow_1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have hpos : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hM1)
      omega
    · exact ((Nat.pow_le_pow_left hpar_le db2').trans (hM_le db2' (by dsimp only [D]; omega))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact ((Nat.pow_le_pow_left hpar_le eb2').trans (hM_le eb2' (by dsimp only [D]; omega))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ⟨D, hfull.weaken ⟨100 * 20 ^ D + 200, fun q => ?_⟩ ⟨100 * 20 ^ D + 200, fun q => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, _, _, h8, h9, h10, h11, h12, h13, h14, _⟩ := hboth q
    set U := (q.2.length + 1) * (passScale q.1 q.2) ^ D
    have h20_1 : 1 ≤ 20 ^ D := Nat.one_le_pow _ _ (by decide)
    have hU20 : U ≤ 20 ^ D * U := Nat.le_mul_of_pos_left U h20_1
    have htot : (100 * 20 ^ D + 200) * (U + 1) =
        100 * (20 ^ D * U) + 200 * U + (100 * 20 ^ D + 200) := by ring
    dsimp only [Function.comp_apply, encIn, encSI, encKS, U] at h1 h2 h3 h4 h5 h8 h9 h10
    dsimp only [Function.comp_apply, encIn, encSI, encKS, U] at h11 h12 h13 h14 hU20 htot ⊢
    rw [htot]; omega
  · obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := hboth q
    set U := (q.2.length + 1) * (passScale q.1 q.2) ^ D
    have h20_1 : 1 ≤ 20 ^ D := Nat.one_le_pow _ _ (by decide)
    have hU20 : U ≤ 20 ^ D * U := Nat.le_mul_of_pos_left U h20_1
    have htot : (100 * 20 ^ D + 200) * (U + 1) =
        100 * (20 ^ D * U) + 200 * U + (100 * 20 ^ D + 200) := by ring
    dsimp only [Function.comp_apply, encIn, encSI, encKS, U] at h1 h2 h3 h4 h6 h7 h8 h9 h10
    dsimp only [Function.comp_apply, encIn, encSI, encKS, U] at h11 h12 h13 h14 hU20 htot ⊢
    rw [htot]; omega

/-- Helper stream for `countLeafSorted` emitting `[total]` on `none`. -/
private def leafTallyStreamGo (st : LeafTallyState) : List (Option DomPoint) → List ℕ
  | [] => []
  | some p :: xs => leafTallyStreamGo (leafTallyStep st p) xs
  | none :: xs => st.total :: leafTallyStreamGo st xs

/-- Native `MultiTapeTM` complexity of `countLeafSorted` via `computableInO_streamFold`. -/
theorem computableInO_countLeafSorted :
    ∃ d, ComputableInO countLeafSorted (encList encDomPoint) encNat
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d) := by
  let encSt := encStateStream encLeafTallyState (encOption encDomPoint)
  let nextOpt : LeafTallyState × Option DomPoint → LeafTallyState := fun q =>
    match q.2 with | some p => leafTallyStep q.1 p | none => q.1
  let emitOpt : LeafTallyState × Option DomPoint → List ℕ := fun q =>
    match q.2 with | some _ => [] | none => [q.1.total]
  have hrec_emit (q : LeafTallyState × List (Option DomPoint)) :
      encList encNat (leafTallyStreamGo q.1 q.2) =
        streamEmit nextOpt (fun r => encList encNat (emitOpt r)) q.1 q.2 := by
    rcases q with ⟨st, xs⟩
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | none => simp only [leafTallyStreamGo, streamEmit, emitOpt, nextOpt, encList_cons,
          encList_nil, List.append_nil, ih]
      | some p => simp only [leafTallyStreamGo, streamEmit, emitOpt, nextOpt, encList_nil,
          List.nil_append, ih]
  have hrec_eq (pts : List DomPoint) :
      leafTallyStreamGo ⟨false, 0, 0, 0⟩ (pts.map some ++ [none]) = [countLeafSorted pts] := by
    have hgo : ∀ (xs : List DomPoint) (st : LeafTallyState),
        leafTallyStreamGo st (xs.map some ++ [none]) = [(xs.foldl leafTallyStep st).total] := by
      intro xs; induction xs with
      | nil => intro st; rfl
      | cons p xs ih =>
        intro st
        simp only [List.map_cons, List.cons_append, leafTallyStreamGo, List.foldl_cons, ih]
    exact hgo pts ⟨false, 0, 0, 0⟩
  let lMaxL (q : LeafTallyState × List (Option DomPoint)) : ℕ :=
    20 * ((encLeafTallyState q.1).length +
      listMax (fun o => (encOption encDomPoint o).length) q.2 +
      Nat.size (q.2.length + 1) + 1)
  have hstate_le (q : LeafTallyState × List (Option DomPoint)) (j : ℕ) (_ : j ≤ q.2.length) :
      (encLeafTallyState (streamState q.1 nextOpt q.2 j)).length ≤ lMaxL q := by
    have hfold : ∀ (xs : List (Option DomPoint)) (st : LeafTallyState),
        let f := xs.foldl (fun s x => nextOpt (s, x)) st
        f.curId.size ≤ max st.curId.size (listMax (fun o => (encOption encDomPoint o).length) xs) ∧
        f.seenRed ≤ st.seenRed + xs.length ∧
        f.total ≤ st.total + xs.length * (st.seenRed + xs.length) := by
      intro xs; induction xs with
      | nil => intro st; exact ⟨le_max_left _ _, Nat.le_add_right _ _, by simp⟩
      | cons x xs ih =>
        intro st; rw [List.foldl_cons, List.length_cons]
        cases x with
        | none =>
          dsimp only [nextOpt]
          obtain ⟨h1a, h1b, h1c⟩ := ih st
          refine ⟨h1a.trans ?_, h1b.trans (by omega), h1c.trans (by nlinarith)⟩
          simp only [listMax, List.map_cons, List.foldr_cons]
          exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
        | some p =>
          have hp_sz : p.subId.size ≤ (encOption encDomPoint (some p)).length := by
            rw [encOption_some, List.length_cons]
            exact (subId_size_le_encDomPoint p).trans (Nat.le_succ _)
          dsimp only [nextOpt, leafTallyStep]
          set seen := if st.hasCur && (p.subId == st.curId) then st.seenRed else 0
          have hseen : seen ≤ st.seenRed := by dsimp only [seen]; split_ifs <;> omega
          cases p.isRed
          · simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨h1a, h1b, h1c⟩ := ih ⟨true, p.subId, seen, st.total + seen⟩
            dsimp only at h1a h1b h1c
            refine ⟨h1a.trans ?_, h1b.trans (by omega), h1c.trans (by nlinarith)⟩
            simp only [listMax, List.map_cons, List.foldr_cons]
            exact max_le (hp_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
              ((le_max_right _ _).trans (le_max_right _ _))
          · simp only [↓reduceIte]
            obtain ⟨h1a, h1b, h1c⟩ := ih ⟨true, p.subId, seen + 1, st.total⟩
            dsimp only at h1a h1b h1c
            refine ⟨h1a.trans ?_, h1b.trans (by omega), h1c.trans (by nlinarith)⟩
            simp only [listMax, List.map_cons, List.foldr_cons]
            exact max_le (hp_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
              ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨h1a, h1b, h1c⟩ := hfold (q.2.take j) q.1
    set s := streamState q.1 nextOpt q.2 j
    have hs_eq : s = (q.2.take j).foldl (fun st x => nextOpt (st, x)) q.1 := rfl
    have htk_max : listMax (fun o => (encOption encDomPoint o).length) (q.2.take j) ≤
        listMax (fun o => (encOption encDomPoint o).length) q.2 :=
      listMax_le fun o ho => le_listMax (f := fun o => (encOption encDomPoint o).length)
        (List.mem_of_mem_take ho)
    have htk_len : (q.2.take j).length ≤ q.2.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hst_id : q.1.curId.size ≤ (encLeafTallyState q.1).length := by
      have := encLeafTallyState_curId_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hst_sr : q.1.seenRed.size ≤ (encLeafTallyState q.1).length := by
      have := encLeafTallyState_seenRed_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hst_tot : q.1.total.size ≤ (encLeafTallyState q.1).length := by
      have := encLeafTallyState_total_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hq2_sz : q.2.length.size ≤ (q.2.length + 1).size := Nat.size_le_size (Nat.le_succ _)
    have hsr_sz : s.seenRed.size ≤ (encLeafTallyState q.1).length + Nat.size (q.2.length + 1) + 1 :=
      by
      have hle : s.seenRed ≤ q.1.seenRed + q.2.length := (hs_eq ▸ h1b).trans (by omega)
      have ha : s.seenRed.size ≤ max q.1.seenRed.size q.2.length.size + 1 :=
        (Nat.size_le_size hle).trans (Nat.size_add_le_max q.1.seenRed q.2.length)
      omega
    have htot_sz : s.total.size ≤
      2 * (encLeafTallyState q.1).length + 3 * Nat.size (q.2.length + 1) + 4 := by
      have hle : s.total ≤ q.1.total + q.2.length * (q.1.seenRed + q.2.length) :=
        (hs_eq ▸ h1c).trans (Nat.add_le_add_left (Nat.mul_le_mul htk_len (by omega)) _)
      have ha1 : s.total.size ≤
        max q.1.total.size (q.2.length * (q.1.seenRed + q.2.length)).size + 1 :=
        (Nat.size_le_size hle).trans (Nat.size_add_le_max _ _)
      have hm1 := Nat.size_mul_le q.2.length (q.1.seenRed + q.2.length)
      have ha2 : (q.1.seenRed + q.2.length).size ≤ max q.1.seenRed.size q.2.length.size + 1 :=
        Nat.size_add_le_max q.1.seenRed q.2.length
      omega
    have hrec : (encLeafTallyState s).length =
        2 * (encBool s.hasCur).length + 1 +
        (2 * s.curId.size + 1 + (2 * s.seenRed.size + 1 + s.total.size)) := by
      simp only [encLeafTallyState_apply, encLeafTallyStateFields, length_encProd,
        encNat_apply, Nat.size_eq_bits_len]
    have hb := encBool_length_le_two s.hasCur
    have hid : s.curId.size ≤ max q.1.curId.size (listMax (fun o =>
      (encOption encDomPoint o).length) (q.2.take j)) :=
      hs_eq ▸ h1a
    dsimp only [lMaxL]; omega
  have hout_le (q : LeafTallyState × List (Option DomPoint)) :
      (encList encNat (leafTallyStreamGo q.1 q.2)).length ≤ (q.2.length + 1) * (4 * lMaxL q + 4) :=
        by
    have hgo_b : ∀ (xs : List (Option DomPoint)) (st : LeafTallyState),
        (leafTallyStreamGo st xs).length ≤ xs.length ∧
        ∀ v ∈ leafTallyStreamGo st xs, v ≤ st.total + xs.length * (st.seenRed + xs.length) := by
      intro xs; induction xs with
      | nil => intro st; simp [leafTallyStreamGo]
      | cons x xs ih =>
        intro st; rw [List.length_cons]
        cases x with
        | none =>
          rw [leafTallyStreamGo, List.length_cons]
          obtain ⟨h1a, h1b⟩ := ih st
          refine ⟨by omega, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv2
          · exact Nat.le_add_right _ _
          · exact (h1b v hv2).trans (by nlinarith)
        | some p =>
          rw [leafTallyStreamGo]
          dsimp only [leafTallyStep]
          set seen := if st.hasCur && (p.subId == st.curId) then st.seenRed else 0
          have hseen : seen ≤ st.seenRed := by dsimp only [seen]; split_ifs <;> omega
          cases p.isRed
          · simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨h1a, h1b⟩ := ih ⟨true, p.subId, seen, st.total + seen⟩
            exact ⟨by omega, fun v hv => (h1b v hv).trans (by dsimp only; nlinarith)⟩
          · simp only [↓reduceIte]
            obtain ⟨h1a, h1b⟩ := ih ⟨true, p.subId, seen + 1, st.total⟩
            exact ⟨by omega, fun v hv => (h1b v hv).trans (by dsimp only; nlinarith)⟩
    obtain ⟨hba, hbb⟩ := hgo_b q.2 q.1
    have hst_sr : q.1.seenRed.size ≤ (encLeafTallyState q.1).length := by
      have := encLeafTallyState_seenRed_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hst_tot : q.1.total.size ≤ (encLeafTallyState q.1).length := by
      have := encLeafTallyState_total_length_le q.1
      simpa only [encNat_apply, Nat.size_eq_bits_len] using this
    have hq2_sz : q.2.length.size ≤ (q.2.length + 1).size := Nat.size_le_size (Nat.le_succ _)
    have hitem : ∀ v ∈ leafTallyStreamGo q.1 q.2, (encNat v).length ≤ lMaxL q := fun v hv => by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      have ha1 : v.size ≤ max q.1.total.size (q.2.length * (q.1.seenRed + q.2.length)).size + 1 :=
        (Nat.size_le_size (hbb v hv)).trans (Nat.size_add_le_max _ _)
      have hm1 := Nat.size_mul_le q.2.length (q.1.seenRed + q.2.length)
      have ha2 : (q.1.seenRed + q.2.length).size ≤ max q.1.seenRed.size q.2.length.size + 1 :=
        Nat.size_add_le_max q.1.seenRed q.2.length
      dsimp only [lMaxL]; omega
    exact (length_encList_le encNat (leafTallyStreamGo q.1 q.2) hitem).trans
      (Nat.mul_le_mul (hba.trans (Nat.le_succ _)) (by omega))
  obtain ⟨df, hsf⟩ := ComputableInO.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_leafTallyNextOpt computableInPolyTime_leafTallyEmitOpt hrec_emit
    (lMax := lMaxL) (B := fun q => (q.2.length + 1) * (lMaxL q + 1)) 1
    (fun q j hj => (hstate_le q j hj).trans (by omega))
    (fun q j hj => by
      have h := le_listMax (f := fun o => (encOption encDomPoint o).length) (List.getElem_mem hj)
      dsimp only [lMaxL]; omega)
    ⟨10, fun q => (hout_le q).trans (by nlinarith)⟩
  have hlmax_bound (pts : List DomPoint) :
      lMaxL (⟨false, 0, 0, 0⟩, pts.map some ++ [none]) + 1 ≤
        300 * (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) := by
    dsimp only [lMaxL]
    have hst0 : (encLeafTallyState ⟨false, 0, 0, 0⟩).length ≤ 12 := by decide
    have hsz1 : 1 ≤ Nat.size (pts.length + 1) := Nat.size_pos.mpr (Nat.succ_pos _)
    have hopt := listMax_appendNone_le pts
    have hsz := size_appendNone_le pts
    omega
  obtain ⟨D, hD2, hgo⟩ := computableInO_appendNoneStreamFold encLeafTallyState encNat
    (⟨false, 0, 0, 0⟩ : LeafTallyState) (C := 300) (by decide) hsf hlmax_bound
  have hhead := (ComputableInO.headD' (enc := encNat) (0 : ℕ)).comp hgo
  have heq_cnt : (fun pts : List DomPoint =>
      (leafTallyStreamGo ⟨false, 0, 0, 0⟩ (pts.map some ++ [none])).headD 0) = countLeafSorted := by
    funext pts; rw [hrec_eq pts]; rfl
  refine ⟨D, (hhead.of_enc_eq fun pts => congrArg encNat (congrFun heq_cnt pts).symm).weaken
    ⟨6000, fun pts => ?_⟩ ⟨6000, fun pts => ?_⟩⟩
  all_goals
    set M := listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1
    set U := (pts.length + 1) * M ^ D
    have hpow_1 : M ≤ M ^ D := Nat.le_self_pow (by omega) M
    have hlen_out : (encList encNat
        (leafTallyStreamGo ⟨false, 0, 0, 0⟩ (pts.map some ++ [none]))).length ≤ 2500 * U := by
      have h1 := hout_le (⟨false, 0, 0, 0⟩, pts.map some ++ [none])
      simp only [List.length_append, List.length_map, List.length_singleton] at h1
      have h2 : (pts.length + 1 + 1) *
          (4 * lMaxL (⟨false, 0, 0, 0⟩, pts.map some ++ [none]) + 4) ≤ 2500 * U := by
        calc _ ≤ (2 * (pts.length + 1)) * (1200 * M ^ D) :=
              Nat.mul_le_mul (by omega) (by have := hlmax_bound pts; omega)
          _ = 2400 * U := by dsimp only [U]; ring
          _ ≤ 2500 * U := by omega
      exact h1.trans h2
    dsimp only [Function.comp_apply, M, U] at hlen_out ⊢
    omega


end MultiTapeComplexity

end Cslib.Algorithms.BentleyDominance
