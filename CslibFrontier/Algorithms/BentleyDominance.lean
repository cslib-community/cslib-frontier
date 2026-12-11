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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat-Point Bentley Multidimensional Dominance Engine

Offline Bentley multidimensional red-blue dominance counting engine on flat worklists
(`List DomPoint`), compiled to native `Turing.MultiTapeTM.ComputableInO` streaming radix-sort and
median-split passes following the dominance-reduction method of [ImpagliazzoPaturiSchneider2013].

## Main definitions

* `Cslib.Algorithms.BentleyDominance.DomPoint`, `encDomPoint`, `DomPassParams`,
  `encDomPassParams`: flat-worklist red/blue point and pass-parameter records with `MultiTapeTM`
  encodings.
* `Cslib.Algorithms.BentleyDominance.bentleyPass`: one complete radix-sort + run-length +
  median-split dominance pass on a flat worklist.
* `Cslib.Algorithms.BentleyDominance.domScore`, `domPairMatch`, `domPairCount`,
  `countLeafSorted`: exact dominance pair count and 1D leaf tally.
* `Cslib.Algorithms.BentleyDominance.BentleyInv`, `potFactor`, `groupPot`, `totalPot`,
  `passScale`: structural invariant, binomial work potential `2 * C(k + d + 1, d + 1) - 1`, and
  per-pass encoding scale parameter.

## Main results

* `Cslib.Algorithms.BentleyDominance.bentleyPass_iterate_spec`: multi-round exactness of
  `domPairCount`, preservation of `BentleyInv`, and monotonicity of `totalPot`.
* `Cslib.Algorithms.BentleyDominance.countLeafSorted_flatMap_range_eq_domPairCount`: leaf-tally
  exactness on grouped leaf streams.
* `Cslib.Algorithms.BentleyDominance.computableInO_bentleyPass`,
  `computableInO_countLeafSorted`: native `MultiTapeTM` `ComputableInO` bounds for one dominance
  pass and the final leaf tally.
* `Cslib.Algorithms.BentleyDominance.domPairCount_perm`, `domScore_reverse_map`,
  `length_le_totalPot`, `length_encDomPoint_le`, `length_encDomPassParams_le`: permutation,
  forward-sum, worklist-length, and encoding-size interface lemmas.

## References

* [ImpagliazzoPaturiSchneider2013]: Russell Impagliazzo, Ramamohan Paturi, and Stefan Schneider,
  *A Satisfiability Algorithm for Sparse Depth Two Threshold Circuits*, FOCS 2013, pp. 479–488.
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
  /-- Nonnegative offset shifting every coordinate into `[0, 2 ^ bCoord)`. -/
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
  have hzero (A B : List DomPoint) (hAB : ∀ p ∈ A, ∀ q ∈ B, p.subId ≠ q.subId) :
      (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    simp only [domPairMatch, decide_eq_false (hAB r hr b hb), Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  unfold domPairCount
  simp only [List.map_append, List.sum_append, List.sum_map_add]
  rw [hzero l₁ l₂ hdisj, hzero l₂ l₁ fun p hp q hq => (hdisj q hq p hp).symm]
  omega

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
private lemma groupPot_mono_k {m k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) :
    m * potFactor k₁ d ≤ m * potFactor k₂ d := by
  refine Nat.mul_le_mul_left m ?_
  have hch : Nat.choose (k₁ + d + 1) (d + 1) ≤ Nat.choose (k₂ + d + 1) (d + 1) :=
    Nat.choose_le_choose (d + 1) (by omega)
  dsimp only [potFactor]
  omega

private lemma length_le_groupPot (G : List DomPoint) : G.length ≤ groupPot G := by
  unfold groupPot
  exact Nat.le_mul_of_pos_right _ (potFactor_pos _ _)

/-- Prefix sum of absolute integer weights advances by `|ws.getD d 0|`. -/
private lemma sum_natAbs_take_succ (ws : List ℤ) (d : ℕ) :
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

private lemma perm_flatMap_range_filter_subId {M : ℕ} {pts : List DomPoint}
    (hsub : ∀ p ∈ pts, p.subId < M) :
    ((List.range M).flatMap fun id => pts.filter fun p => p.subId == id).Perm pts := by
  induction pts with
  | nil =>
    have hnil : ((List.range M).flatMap fun _ => ([] : List DomPoint)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    simp [hnil]
  | cons a l ih =>
    have ha : a.subId < M := hsub a (List.mem_cons_self ..)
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
          exact (List.Perm.append_left _ (ihx hnd.2 hmem')).trans List.perm_middle
    exact (hstep (List.range M) List.nodup_range (List.mem_range.mpr ha)).trans
      (List.Perm.cons a (ih fun p hp => hsub p (List.mem_cons_of_mem _ hp)))

/-- Total active point count is bounded by `totalPot M pts`. -/
lemma length_le_totalPot {M : ℕ} {pts : List DomPoint}
    (hsub : ∀ p ∈ pts, p.subId < M) : pts.length ≤ totalPot M pts := by
  have hpart : pts.length =
      ((List.range M).map fun id => (pts.filter fun p => p.subId == id).length).sum := by
    rw [← (perm_flatMap_range_filter_subId hsub).length_eq, List.length_flatMap]
  rw [hpart, totalPot]
  exact List.sum_le_sum fun _ _ => length_le_groupPot _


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

private lemma splitGroup_of_coords_nil (topW : List ℤ) (G : List DomPoint)
    (h : ∀ p ∈ G, p.coords = []) :
    splitGroup topW G = G.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ := by
  have hgo : ∀ (pos : ℕ) (xs : List DomPoint), (∀ p ∈ xs, p.coords = []) →
      splitGroupGo topW G.length pos xs = xs.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ := by
    intro pos xs hnil
    induction xs generalizing pos with
    | nil => rfl
    | cons p xs ih =>
      have hp0 := hnil p (List.mem_cons_self ..)
      simp only [splitGroupGo, splitEmit, hp0, List.singleton_append, List.map_cons,
        ih (pos + 1) fun q hq => hnil q (List.mem_cons_of_mem _ hq)]
  exact hgo 0 G h

private lemma splitGroup_of_length_le_one (topW : List ℤ) (G : List DomPoint)
    (hlen : G.length ≤ 1) (h : ∀ p ∈ G, p.coords ≠ []) :
    splitGroup topW G = [] := by
  have hgo : ∀ (pos : ℕ) (xs : List DomPoint), (∀ p ∈ xs, p.coords ≠ []) →
      splitGroupGo topW G.length pos xs = [] := by
    intro pos xs hxs
    induction xs generalizing pos with
    | nil => rfl
    | cons p xs ih =>
      have hp := hxs p (List.mem_cons_self ..)
      cases hc : p.coords with
      | nil => exact absurd hc hp
      | cons a rest =>
        simp only [splitGroupGo, splitEmit, hc, hlen, ↓reduceIte, List.nil_append]
        exact ih (pos + 1) fun q hq => hxs q (List.mem_cons_of_mem _ hq)
  exact hgo 0 G h

private lemma list_range_mul (A B : ℕ) :
    List.range (A * B) = (List.range A).flatMap fun a => (List.range B).map (a * B + ·) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

private lemma flatMap_ite_eq {α β : Type*} [DecidableEq α] (xs : List α) (a : α) (f : α → List β) :
    (xs.flatMap fun k => if k = a then f k else []) =
      (xs.filter fun k => decide (k = a)).flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    by_cases hx : x = a
    · simp only [hx, ↓reduceIte, decide_true, List.flatMap_cons, ih]
    · simp only [hx, ↓reduceIte, decide_false, Bool.false_eq_true, List.nil_append, ih]

private lemma perm_splitGroup_half (topW : List ℤ) (d' len : ℕ) (hlen : 2 ≤ len)
    (isRight : Bool) (pos : ℕ) (xs : List DomPoint)
    (hpos : if isRight then len / 2 ≤ pos else pos + xs.length ≤ len / 2)
    (hxs : ∀ p ∈ xs, p.coords.length = d' + 1) :
    let wj : ℤ := if isRight then topW.getD d' 0 else 0
    let cSelf : ℕ := if isRight then 1 else 0
    (splitGroupGo topW len pos xs).Perm
      ((xs.map fun p => ⟨4 * p.subId + cSelf, p.isRed, p.coords, p.acc⟩) ++
       ((xs.filter fun p => p.isRed == isRight).map
         fun p => ⟨4 * p.subId + 2, isRight, p.coords.tail, p.acc + wj⟩) ++
       ((xs.filter fun p => p.isRed != isRight).map
         fun p => ⟨4 * p.subId + 3, !isRight, p.coords.tail, p.acc⟩)) := by
  have hlen_not : ¬ len ≤ 1 := by omega
  induction xs generalizing pos with
  | nil => simp [splitGroupGo]
  | cons p xs ih =>
    have hp := hxs p (List.mem_cons_self ..)
    cases hc : p.coords with
    | nil =>
      rw [hc] at hp
      simp at hp
    | cons a rest =>
      have hrest_len : rest.length = d' := by
        rw [hc, List.length_cons] at hp
        omega
      have hpos' : if isRight then len / 2 ≤ pos + 1 else pos + 1 + xs.length ≤ len / 2 := by
        cases isRight <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hpos ⊢ <;> omega
      have ih' := ih (pos + 1) hpos' fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      cases isRight
      · have hlt : pos < len / 2 := by
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hpos
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false, Bool.bne_false,
          splitGroupGo, splitEmit, hc, hlen_not, hlt, List.map_cons, List.filter_cons] at ih' ⊢
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.map_cons, hc,
            List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ List.perm_middle.symm
        · simp only [↓reduceIte, Bool.true_beq, Bool.false_eq_true, List.map_cons, hc,
            List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ (List.perm_middle.symm.trans
            (List.Perm.append_left _ List.perm_middle.symm))
      · have hnot_lt : ¬ pos < len / 2 := by
          simp only [↓reduceIte] at hpos
          omega
        simp only [↓reduceIte, Bool.not_true, Bool.bne_true, splitGroupGo, splitEmit, hc, hlen_not,
          hnot_lt, hrest_len, List.map_cons, List.filter_cons] at ih' ⊢
        cases hred : p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_beq, Bool.not_true, Bool.not_false,
            List.map_cons, hc, List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ (List.perm_middle.symm.trans
            (List.Perm.append_left _ List.perm_middle.symm))
        · simp only [↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
            List.map_cons, hc, List.tail_cons]
          refine (List.Perm.append_left _ ih').trans ?_
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          exact List.Perm.cons _ List.perm_middle.symm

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
  have hsg_lr : splitGroup topW G = splitGroupGo topW G.length 0 (L ++ R) :=
    congrArg (splitGroupGo topW G.length 0) (List.take_append_drop mid G).symm
  rw [hsg_lr, hgo_append, Nat.zero_add, hLlen]
  have hpL := perm_splitGroup_half topW d' G.length hlen false 0 L (by simp [hLlen, mid])
    fun p hp => hdim p (List.mem_of_mem_take hp)
  have hpR := perm_splitGroup_half topW d' G.length hlen true mid R (by simp [mid])
    fun p hp => hdim p (List.mem_of_mem_drop hp)
  have hL_f : (fun p : DomPoint => p.isRed == false) = (fun p => !p.isRed) := by
    funext p; cases p.isRed <;> rfl
  have hL_t : (fun p : DomPoint => p.isRed != false) = (fun p => p.isRed) := by
    funext p; cases p.isRed <;> rfl
  have hR_t : (fun p : DomPoint => p.isRed == true) = (fun p => p.isRed) := by
    funext p; cases p.isRed <;> rfl
  have hR_f : (fun p : DomPoint => p.isRed != true) = (fun p => !p.isRed) := by
    funext p; cases p.isRed <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false,
    Bool.not_true, hL_f, hL_t, hR_t, hR_f] at hpL hpR
  refine (hpL.append hpR).trans ?_
  dsimp only [C0, C1, C2, C3, wj]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  have h1 := List.perm_append_comm_assoc
    ((L.filter fun p => !p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 2) false p.coords.tail p.acc) ++
      (L.filter fun p => p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 3) true p.coords.tail p.acc))
    (R.map (fun p => DomPoint.mk (4 * p.subId + 1) p.isRed p.coords p.acc))
    ((R.filter fun p => p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 2) true p.coords.tail (p.acc + topW.getD d' 0)) ++
      (R.filter fun p => !p.isRed).map
        (fun p => DomPoint.mk (4 * p.subId + 3) false p.coords.tail p.acc))
  simp only [List.append_assoc] at h1
  exact h1.trans (List.Perm.append_left _
    (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)))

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

private lemma domPairCount_cross_eq (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (A B : List DomPoint) (off : ℕ) (δ : ℤ)
    (hmatch : ∀ r ∈ A, r.isRed = true → ∀ b ∈ B, b.isRed = false →
      r.acc + δ + domScore topW r.coords.tail b.coords.tail =
        r.acc + domScore topW r.coords b.coords) :
    domPairCount topW P
      ((A.filter fun p => p.isRed).map
          (fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩) ++
        (B.filter fun p => !p.isRed).map
          (fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)) =
      (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum := by
  have hsum_filter (X : List DomPoint) (q : DomPoint → Bool) (f : DomPoint → ℕ)
      (hz : ∀ x ∈ X, q x = false → f x = 0) : ((X.filter q).map f).sum = (X.map f).sum := by
    induction X with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hqa : q a
      · simp only [Bool.false_eq_true, ↓reduceIte, hz a (List.mem_cons_self ..) hqa, zero_add]
        exact ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        rw [ih fun x hx => hz x (List.mem_cons_of_mem _ hx)]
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
        simp only [domPairMatch, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hzb := hzero_blue
    ((A.filter fun p => p.isRed).map
        (fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩) ++
      (B.filter fun p => !p.isRed).map
        (fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩))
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
  have houter_eq : ((A.filter fun p => p.isRed).map
      ((fun r => ((B.filter fun p => !p.isRed).map
        ((fun b => if domPairMatch topW P r b then 1 else 0) ∘
          fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)).sum) ∘
        fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩)) =
      (A.filter fun p => p.isRed).map
        fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum := by
    refine List.map_congr_left fun r hr => ?_
    have hrA := (List.mem_filter.mp hr).1
    have hrT := (List.mem_filter.mp hr).2
    have hmap_eq : ((B.filter fun p => !p.isRed).map
        ((fun b => if domPairMatch topW P
          ⟨4 * r.subId + off, true, r.coords.tail, r.acc + δ⟩ b then 1 else 0) ∘
          fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)) =
        (B.filter fun p => !p.isRed).map
          fun b => if domPairMatch topW P r b then 1 else 0 := by
      refine List.map_congr_left fun b hb => ?_
      have hbB := (List.mem_filter.mp hb).1
      have hbF : b.isRed = false := by
        have h1 := (List.mem_filter.mp hb).2
        cases hbc : b.isRed <;> simp_all
      simp only [Function.comp_apply, domPairMatch, hrT, hbF, Bool.not_false, Bool.and_true,
        hmatch r hrA hrT b hbB hbF,
        show (4 * r.subId + off = 4 * b.subId + off) ↔ (r.subId = b.subId) by omega]
    dsimp only [Function.comp_apply]
    rw [hmap_eq]
    exact hsum_filter B (fun p => !p.isRed) _ fun b _ hbT => by
      have hbT' : b.isRed = true := by
        cases h : b.isRed <;> simp_all
      simp only [domPairMatch, hbT', Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
  rw [houter_eq]
  exact hsum_filter A (fun p => p.isRed) _ fun r _ hrF =>
    List.sum_eq_zero fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      simp only [domPairMatch, hrF, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private lemma domPairCount_splitGroup_eq (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (id d : ℕ) (G : List DomPoint)
    (hid : ∀ p ∈ G, p.subId = id) (hdim : ∀ p ∈ G, p.coords.length = d)
    (hsort : ∀ i j (hi : i < G.length) (hj : j < G.length), i < j →
      G[i].coords.headD 0 < G[j].coords.headD 0 ∨
        (G[i].coords.headD 0 = G[j].coords.headD 0 ∧ (G[i].isRed = false ∨ G[j].isRed = true))) :
    domPairCount topW P (splitGroup topW G) = domPairCount topW P G := by
  rcases d with _ | d'
  · rw [splitGroup_of_coords_nil topW G fun p hp => List.eq_nil_of_length_eq_zero (hdim p hp)]
    have hEq := domPairCount_map_shift_subId topW P 0 G
    simpa only [Nat.add_zero] using (by
      have hmap : (G.map fun p => DomPoint.mk (4 * p.subId) p.isRed [] p.acc) =
          G.map fun p => ⟨4 * p.subId + 0, p.isRed, p.coords, p.acc⟩ :=
        List.map_congr_left fun p hp => by
          simp [List.eq_nil_of_length_eq_zero (hdim p hp)]
      rw [hmap, hEq])
  · by_cases hlen : G.length ≤ 1
    · rw [splitGroup_of_length_le_one topW G hlen fun p hp hnil => by
        have := hdim p hp
        rw [hnil] at this
        simp at this]
      unfold domPairCount
      rcases G with _ | ⟨p, _ | ⟨q, t⟩⟩
      · rfl
      · simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, domPairMatch]
        cases p.isRed <;> rfl
      · simp at hlen
    · set mid := G.length / 2
      let L := G.take mid
      let R := G.drop mid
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
      rw [domPairCount_perm topW P (perm_splitGroup_children topW d' G (by omega) hdim)]
      have hC0_id : ∀ p ∈ C0, p.subId = 4 * id := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact congrArg (4 * ·) (hid q (List.mem_of_mem_take hq))
      have hC1_id : ∀ p ∈ C1, p.subId = 4 * id + 1 := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact congrArg (4 * · + 1) (hid q (List.mem_of_mem_drop hq))
      have hC2_id : ∀ p ∈ C2, p.subId = 4 * id + 2 :=
        splitCross_mem_subId hid (fun _ => rfl) (fun _ => rfl)
      have hC3_id : ∀ p ∈ C3, p.subId = 4 * id + 3 :=
        splitCross_mem_subId hid (fun _ => rfl) (fun _ => rfl)
      rw [domPairCount_append_disjoint topW P (fun p hp q hq => by
            rcases List.mem_append.mp hp with h12 | h2
            · rcases List.mem_append.mp h12 with h0 | h1
              · rw [hC0_id p h0, hC3_id q hq]
                omega
              · rw [hC1_id p h1, hC3_id q hq]
                omega
            · rw [hC2_id p h2, hC3_id q hq]
              omega),
          domPairCount_append_disjoint topW P (fun p hp q hq => by
            rcases List.mem_append.mp hp with h0 | h1
            · rw [hC0_id p h0, hC2_id q hq]
              omega
            · rw [hC1_id p h1, hC2_id q hq]
              omega),
          domPairCount_append_disjoint topW P (fun p hp q hq => by
            rw [hC0_id p hp, hC1_id q hq]
            omega)]
      let pairSum (A B : List DomPoint) : ℕ :=
        (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum
      have hG_quad : domPairCount topW P G =
          pairSum L L + pairSum R R + pairSum R L + pairSum L R := by
        conv_lhs => rw [(List.take_append_drop mid G).symm]
        unfold domPairCount pairSum
        dsimp only [L, R]
        simp only [List.map_append, List.sum_append, List.sum_map_add]
        omega
      have hLR_ord : ∀ b ∈ L, ∀ r ∈ R,
          b.coords.headD 0 < r.coords.headD 0 ∨
            (b.coords.headD 0 = r.coords.headD 0 ∧ (b.isRed = false ∨ r.isRed = true)) := by
        intro b hb r hr
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        have hiG : i < G.length := by
          rw [hLlen] at hi
          omega
        have hjG : mid + j < G.length := by
          simp only [R, List.length_drop] at hj
          omega
        simpa only [L, R, List.getElem_take, List.getElem_drop] using
          hsort i (mid + j) hiG hjG (by rw [hLlen] at hi; omega)
      have hC0_eq : domPairCount topW P C0 = pairSum L L :=
        domPairCount_map_shift_subId topW P 0 L
      have hC1_eq : domPairCount topW P C1 = pairSum R R :=
        domPairCount_map_shift_subId topW P 1 R
      have hC2_eq : domPairCount topW P C2 = pairSum R L := by
        rw [domPairCount_perm topW P List.perm_append_comm]
        refine domPairCount_cross_eq topW P R L 2 wj fun r hrR _ b hbL _ => ?_
        have hle_hd : b.coords.headD 0 ≤ r.coords.headD 0 := by
          rcases hLR_ord b hbL r hrR with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        have hr_dim := hdim r (List.mem_of_mem_drop hrR)
        have hb_dim := hdim b (List.mem_of_mem_take hbL)
        cases hrc : r.coords with
        | nil =>
          rw [hrc] at hr_dim
          simp at hr_dim
        | cons ra rrest =>
          cases hbc : b.coords with
          | nil =>
            rw [hbc] at hb_dim
            simp at hb_dim
          | cons ba brest =>
            have hrlen : rrest.length = d' := by
              rw [hrc, List.length_cons] at hr_dim
              omega
            rw [hrc, hbc] at hle_hd
            simp only [List.headD_cons] at hle_hd
            simp only [List.tail_cons, domScore, hle_hd, ↓reduceIte, hrlen, wj]
            ring
      have hC3_eq : domPairCount topW P C3 = pairSum L R := by
        have hC3' : C3 =
            (L.filter fun p => p.isRed).map (fun p => ⟨4 * p.subId + 3, true, p.coords.tail,
              p.acc + 0⟩) ++
            (R.filter fun p => !p.isRed).map (fun p => ⟨4 * p.subId + 3, false, p.coords.tail,
              p.acc⟩) := by simp only [C3, add_zero]
        rw [hC3']
        refine domPairCount_cross_eq topW P L R 3 0 fun r hrL hrT b hbR hbF => ?_
        have hlt_hd : r.coords.headD 0 < b.coords.headD 0 := by
          rcases hLR_ord r hrL b hbR with hlt | ⟨_, hcol⟩
          · exact hlt
          · simp [hrT, hbF] at hcol
        have hr_dim := hdim r (List.mem_of_mem_take hrL)
        have hb_dim := hdim b (List.mem_of_mem_drop hbR)
        cases hrc : r.coords with
        | nil =>
          rw [hrc] at hr_dim
          simp at hr_dim
        | cons ra rrest =>
          cases hbc : b.coords with
          | nil =>
            rw [hbc] at hb_dim
            simp at hb_dim
          | cons ba brest =>
            rw [hrc, hbc] at hlt_hd
            simp only [List.headD_cons] at hlt_hd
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
  have hsorted :
      ((radixSortLSB (1 + par.bCoord + par.bSub) (pts.map fun p => (domSortKey par p, p))).map
        Prod.snd) = (List.range (2 ^ par.bSub)).flatMap grp := by
    rw [radixSortLSB_eq, List.map_flatMap]
    have hpow : 2 ^ (1 + par.bCoord + par.bSub) = 2 ^ par.bSub * 2 ^ (1 + par.bCoord) := by
      rw [← pow_add, Nat.add_comm]
    rw [hpow, list_range_mul, List.flatMap_assoc]
    refine List.flatMap_congr fun id hid => ?_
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
        rw [Nat.add_comm 1 par.bCoord, pow_succ']
        omega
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
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        ring
    simpa only [Function.comp_def, List.map_id'] using hf
  rw [hsorted]
  have hgrp_id : ∀ id, ∀ p ∈ grp id, p.subId = id := fun id p hp =>
    beq_iff_eq.mp (List.mem_filter.mp ((perm_sortGroup par (pts.filter fun q => q.subId == id)
      (fun q hq => hc q (List.mem_filter.mp hq).1)).subset hp)).2
  have hrls : computeRunLengths ((List.range (2 ^ par.bSub)).flatMap grp) =
      ((List.range (2 ^ par.bSub)).filter fun id => !(grp id).isEmpty).map
        fun id => (id, (grp id).length) := by
    have hnd_g : (((List.range (2 ^ par.bSub)).map fun id => (id, grp id)).map Prod.fst).Nodup := by
      rw [List.map_map]
      simpa only [Function.comp_def, List.map_id'] using List.nodup_range (n := 2 ^ par.bSub)
    rw [← List.flatMap_map (f := fun id => (id, grp id)) (g := Prod.snd),
      computeRunLengths_groups _ hnd_g (fun g hg p hp => by
        obtain ⟨id, _, rfl⟩ := List.mem_map.mp hg
        exact hgrp_id id p hp),
      List.filter_map, List.map_map]
    rfl
  rw [hrls]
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
    rw [radixSortLSB_eq, List.map_flatMap,
      show 2 ^ (1 + par.bSub) = 2 ^ par.bSub * 2 by rw [Nat.add_comm 1 par.bSub, pow_succ],
      list_range_mul, List.flatMap_assoc]
    refine List.flatMap_congr fun id hid => ?_
    have hid_lt : id < 2 ^ par.bSub := List.mem_range.mp hid
    have hrange2 : (List.range 2).map (id * 2 + ·) = [2 * id, 2 * id + 1] := by
      change [id * 2 + 0, id * 2 + 1] = [2 * id, 2 * id + 1]
      rw [add_zero, Nat.mul_comm id 2]
    rw [hrange2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      List.map_append]
    have hev_hdr (k : ℕ) (hk : k < 2 ^ par.bSub) :
        evalBits (1 + par.bSub) (false :: BitString.lowBits par.bSub k) = 2 * k := by
      rw [Nat.add_comm 1 par.bSub, evalBits_cons, evalBits_lowBits par.bSub _ hk]
      simp
    have hev_pt (p : DomPoint) (hp : p.subId < 2 ^ par.bSub) :
        evalBits (1 + par.bSub) (true :: BitString.lowBits par.bSub p.subId) = 2 * p.subId + 1 := by
      rw [Nat.add_comm 1 par.bSub, evalBits_cons, evalBits_lowBits par.bSub _ hp]
      rfl
    have hpt_even : (ptItems.filter fun x => evalBits (1 + par.bSub) x.1 == 2 * id) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨id', hid', hpg⟩ := List.mem_flatMap.mp hp
        rw [hev_pt p (by rw [hgrp_id id' p hpg]; exact List.mem_range.mp hid')]
        simp only [beq_iff_eq]
        omega
    have hhdr_odd : (hdrItems.filter fun x => evalBits (1 + par.bSub) x.1 == 2 * id + 1) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        obtain ⟨id', hid', rfl⟩ := List.mem_map.mp hq
        rw [hev_hdr id' (List.mem_range.mp (List.mem_filter.mp hid').1)]
        simp only [beq_iff_eq]
        omega
    have hhdr_even : (hdrItems.filter fun x => evalBits (1 + par.bSub) x.1 == 2 * id).map Prod.snd =
        if (grp id).isEmpty then [] else [Sum.inl (grp id).length] := by
      dsimp only [hdrItems]
      rw [List.map_map, List.filter_map, List.map_map, List.filter_filter]
      have hf : ((List.range (2 ^ par.bSub)).filter fun k =>
          (evalBits (1 + par.bSub) (false :: BitString.lowBits par.bSub k) == 2 * id) &&
            !(grp k).isEmpty) =
          if (grp id).isEmpty then [] else [id] := by
        rw [List.filter_congr (q := fun k => (k == id) && !(grp k).isEmpty) fun k hk => by
          rw [hev_hdr k (List.mem_range.mp hk), Bool.eq_iff_iff, Bool.and_eq_true,
            Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩]
        cases hemp : (grp id).isEmpty
        · exact list_range_filter_unique hid_lt _ (by simp [hemp])
            (fun j _ hne => by simp [beq_eq_false_iff_ne.mpr hne])
        · exact List.filter_eq_nil_iff.mpr fun j _ => by
            by_cases hji : j = id
            · subst hji
              simp [hemp]
            · simp [beq_eq_false_iff_ne.mpr hji]
      dsimp only [Function.comp_def]
      rw [hf]
      cases (grp id).isEmpty <;> rfl
    have hpt_odd : (ptItems.filter fun x =>
        evalBits (1 + par.bSub) x.1 == 2 * id + 1).map Prod.snd = (grp id).map Sum.inr := by
      dsimp only [ptItems]
      rw [List.filter_map, List.map_map, List.filter_flatMap]
      have hfm : ((List.range (2 ^ par.bSub)).flatMap fun k =>
            (grp k).filter fun p =>
              evalBits (1 + par.bSub) (true :: BitString.lowBits par.bSub p.subId) == 2 * id + 1) =
          grp id := by
        rw [List.flatMap_congr (g := fun k => if k = id then grp k else []) fun k hk => by
          by_cases hki : k = id
          · subst hki
            simp only [↓reduceIte]
            exact List.filter_eq_self.mpr fun p hp => by
              rw [hev_pt p (by rw [hgrp_id k p hp]; exact hid_lt), hgrp_id k p hp]
              simp
          · simp only [hki, ↓reduceIte]
            exact List.filter_eq_nil_iff.mpr fun p hp => by
              rw [hev_pt p (by rw [hgrp_id k p hp]; exact List.mem_range.mp hk), hgrp_id k p hp]
              simp only [beq_iff_eq]
              omega,
          flatMap_ite_eq, list_range_filter_unique hid_lt (fun k => decide (k = id))
            (by simp) (fun j _ hne => by simp [hne]), List.flatMap_singleton]
      simpa only [Function.comp_def] using congrArg (List.map Sum.inr) hfm
    rw [hpt_even, hhdr_odd, List.map_nil, List.append_nil, List.nil_append, hhdr_even, hpt_odd]
    cases hemp : (grp id).isEmpty
    · rfl
    · rw [List.isEmpty_iff.mp hemp]
      rfl
  rw [hmerged]
  have hsplit_go : ∀ (len pos : ℕ) (xs : List DomPoint) (rest : List (Sum ℕ DomPoint)),
      runSplitStream.go par.topWeights ⟨len, pos⟩ (xs.map Sum.inr ++ rest) =
        splitGroupGo par.topWeights len pos xs ++
          runSplitStream.go par.topWeights ⟨len, pos + xs.length⟩ rest := by
    intro len pos xs rest
    induction xs generalizing pos with
    | nil => simp [splitGroupGo]
    | cons p xs ih =>
      simp only [List.map_cons, List.cons_append, runSplitStream.go, splitNext, splitGroupGo,
        List.append_assoc, List.length_cons]
      congr 1
      simpa only [Nat.add_assoc, Nat.add_comm 1 xs.length] using ih (pos + 1)
  have hsplit_all : ∀ (xs : List ℕ) (st : SplitState),
      runSplitStream.go par.topWeights st
        (xs.flatMap fun id =>
          if (grp id).isEmpty then [] else Sum.inl (grp id).length :: (grp id).map Sum.inr) =
      xs.flatMap fun id => splitGroup par.topWeights (grp id) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons id xs ih =>
      intro st
      simp only [List.flatMap_cons]
      cases hemp : (grp id).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, runSplitStream.go, splitEmit,
          splitNext, List.nil_append]
        rw [hsplit_go, ih]
        rfl
      · simp only [↓reduceIte, List.nil_append, List.isEmpty_iff.mp hemp, splitGroup, splitGroupGo]
        exact ih st
  exact hsplit_all (List.range (2 ^ par.bSub)) ⟨0, 0⟩

private lemma filter_append4_subId {SG C0 C1 C2 C3 : List DomPoint} {id : ℕ}
    (hperm : SG.Perm (C0 ++ C1 ++ C2 ++ C3))
    (h0 : ∀ p ∈ C0, p.subId = 4 * id) (h1 : ∀ p ∈ C1, p.subId = 4 * id + 1)
    (h2 : ∀ p ∈ C2, p.subId = 4 * id + 2) (h3 : ∀ p ∈ C3, p.subId = 4 * id + 3) :
    (SG.filter fun p => p.subId == 4 * id).Perm C0 ∧
    (SG.filter fun p => p.subId == 4 * id + 1).Perm C1 ∧
    (SG.filter fun p => p.subId == 4 * id + 2).Perm C2 ∧
    (SG.filter fun p => p.subId == 4 * id + 3).Perm C3 := by
  have heq (c : ℕ) (Cc : List DomPoint) (hCc : ∀ p ∈ Cc, p.subId = 4 * id + c) :
      Cc.filter (fun p => p.subId == 4 * id + c) = Cc :=
    List.filter_eq_self.mpr fun p hp => beq_iff_eq.mpr (hCc p hp)
  have hnil {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) (Cc : List DomPoint)
      (hCc : ∀ p ∈ Cc, p.subId = 4 * id + c₁) :
      Cc.filter (fun p => p.subId == 4 * id + c₂) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by
      rw [hCc p hp]
      simp only [beq_iff_eq]
      omega
  have h0' : ∀ p ∈ C0, p.subId = 4 * id + 0 := fun p hp => by
    rw [Nat.add_zero]
    exact h0 p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hperm.filter (fun p => p.subId == 4 * id + 0)
    simp only [List.filter_append] at h
    rw [heq 0 C0 h0', hnil (by omega : 1 ≠ 0) C1 h1, hnil (by omega : 2 ≠ 0) C2 h2,
      hnil (by omega : 3 ≠ 0) C3 h3, List.append_nil, List.append_nil, List.append_nil] at h
    simpa only [Nat.add_zero] using h
  · have h := hperm.filter (fun p => p.subId == 4 * id + 1)
    simp only [List.filter_append] at h
    rw [hnil (by omega : 0 ≠ 1) C0 h0', heq 1 C1 h1, hnil (by omega : 2 ≠ 1) C2 h2,
      hnil (by omega : 3 ≠ 1) C3 h3, List.nil_append, List.append_nil, List.append_nil] at h
    exact h
  · have h := hperm.filter (fun p => p.subId == 4 * id + 2)
    simp only [List.filter_append] at h
    rw [hnil (by omega : 0 ≠ 2) C0 h0', hnil (by omega : 1 ≠ 2) C1 h1, heq 2 C2 h2,
      hnil (by omega : 3 ≠ 2) C3 h3, List.nil_append, List.nil_append, List.append_nil] at h
    exact h
  · have h := hperm.filter (fun p => p.subId == 4 * id + 3)
    simp only [List.filter_append] at h
    rw [hnil (by omega : 0 ≠ 3) C0 h0', hnil (by omega : 1 ≠ 3) C1 h1,
      hnil (by omega : 2 ≠ 3) C2 h2, heq 3 C3 h3, List.nil_append, List.nil_append,
      List.nil_append] at h
    exact h

private lemma groupPot_of_perm {Gc Cc : List DomPoint} {dc : ℕ} (hp : Gc.Perm Cc)
    (hd : ∀ p ∈ Cc, p.coords.length = dc) :
    groupPot Gc = Cc.length * potFactor (Nat.clog 2 Cc.length) dc := by
  unfold groupPot
  rw [hp.length_eq]
  cases hGc : Gc with
  | nil =>
    have hlen0 : Cc.length = 0 := by
      rw [← hp.length_eq, hGc]
      rfl
    rw [hlen0, zero_mul, zero_mul]
  | cons q rest =>
    have hq : q ∈ Cc := hp.subset (hGc ▸ List.mem_cons_self ..)
    simp only [List.headD_cons, hd q hq]

/-- Per-group invariant and potential preservation across `splitGroup`. -/
private lemma splitGroup_step_props (par : DomPassParams) (R A D₀ t id : ℕ) (ht : t < R)
    (G : List DomPoint) (hG_id : ∀ p ∈ G, p.subId = id)
    (hG_len : ∀ p ∈ G, p.coords.length ≤ D₀)
    (hG_coord : ∀ p ∈ G, ∀ a ∈ p.coords,
      0 ≤ a + par.coordShift ∧ (a + par.coordShift).toNat < 2 ^ par.bCoord)
    (hG_acc : ∀ p ∈ G,
      p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A)
    (hG_unif : ∀ p ∈ G, ∀ q ∈ G, p.coords.length = q.coords.length)
    (hG_bud : ∀ p ∈ G, p.coords.length = 0 ∨ Nat.clog 2 G.length + p.coords.length ≤ R - t) :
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
  intro SG
  cases hG_nil : G with
  | nil =>
    have hSG : SG = [] := by simp [SG, hG_nil, splitGroup, splitGroupGo]
    simp only [hSG, List.not_mem_nil, false_implies, implies_true, List.filter_nil, groupPot,
      List.length_nil, zero_mul, add_zero, le_refl, and_self]
  | cons p₀ restG =>
    have hp₀_G : p₀ ∈ G := hG_nil ▸ List.mem_cons_self ..
    have hdim_all : ∀ p ∈ G, p.coords.length = p₀.coords.length := fun p hp =>
      hG_unif p hp p₀ hp₀_G
    have hbud_G := hG_bud p₀ hp₀_G
    cases hd0 : p₀.coords.length with
    | zero =>
      have hSG_eq : SG = G.map fun p => ⟨4 * p.subId, p.isRed, [], p.acc⟩ :=
        splitGroup_of_coords_nil par.topWeights G fun p hp =>
          List.eq_nil_of_length_eq_zero ((hdim_all p hp).trans hd0)
      have hSG_mem0 {p : DomPoint} (hp : p ∈ SG) :
          ∃ q ∈ G, p = ⟨4 * q.subId, q.isRed, [], q.acc⟩ := by
        rw [hSG_eq] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ⟨q, hq, rfl⟩
      have hSG_nil {p : DomPoint} (hp : p ∈ SG) : p.coords = [] := by
        obtain ⟨_, _, rfl⟩ := hSG_mem0 hp
        rfl
      have hfilt0 : SG.filter (fun p => p.subId == 4 * id) = SG :=
        List.filter_eq_self.mpr fun p hp => by
          obtain ⟨q, hq, rfl⟩ := hSG_mem0 hp
          simp only [hG_id q hq, beq_self_eq_true]
      have hfilt_pos (c : ℕ) (hc1 : 1 ≤ c) : SG.filter (fun p => p.subId == 4 * id + c) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          obtain ⟨q, hq, rfl⟩ := hSG_mem0 hp
          simp only [hG_id q hq, beq_iff_eq]
          omega
      refine ⟨fun p hp => (hSG_nil hp).symm ▸ Nat.zero_le _,
        fun p hp _ ha => (List.not_mem_nil (hSG_nil hp ▸ ha)).elim,
        fun p hp => by
          obtain ⟨q, hq, rfl⟩ := hSG_mem0 hp
          simpa only [(hdim_all q hq).trans hd0, List.length_nil] using hG_acc q hq,
        fun c _ => by
          rcases Nat.eq_zero_or_pos c with rfl | hc1
          · rw [Nat.add_zero, hfilt0]
            exact ⟨fun p hp q hq => by rw [hSG_nil hp, hSG_nil hq],
              fun p hp => Or.inl (congrArg List.length (hSG_nil hp))⟩
          · rw [hfilt_pos c hc1]
            simp,
        ?_⟩
      rw [hfilt0, hfilt_pos 1 (by omega), hfilt_pos 2 (by omega), hfilt_pos 3 (by omega)]
      unfold groupPot
      rw [hSG_eq, List.length_map, List.length_nil, zero_mul, add_zero, add_zero, add_zero, hG_nil]
      simp only [List.map_cons, List.headD_cons, hd0, List.length_nil, le_refl]
    | succ d' =>
      have hG_d : ∀ p ∈ G, p.coords.length = d' + 1 := fun p hp => (hdim_all p hp).trans hd0
      have hbud_nz : Nat.clog 2 G.length + (d' + 1) ≤ R - t := by
        rw [hd0] at hbud_G
        exact hbud_G.resolve_left (Nat.succ_ne_zero d')
      by_cases hlen1 : G.length ≤ 1
      · have hSG : SG = [] := splitGroup_of_length_le_one par.topWeights G hlen1 fun p hp hnil => by
          have := hG_d p hp
          rw [hnil] at this
          simp at this
        simp only [hSG, List.not_mem_nil, false_implies, implies_true, List.filter_nil, groupPot,
          List.length_nil, zero_mul, add_zero, Nat.zero_le, and_self]
      · have hm2 : 2 ≤ G.length := by omega
        set mid := G.length / 2
        let L := G.take mid
        let R_l := G.drop mid
        let wj : ℤ := par.topWeights.getD d' 0
        let C0 : List DomPoint := L.map fun p => ⟨4 * p.subId, p.isRed, p.coords, p.acc⟩
        let C1 : List DomPoint := R_l.map fun p => ⟨4 * p.subId + 1, p.isRed, p.coords, p.acc⟩
        let C2 : List DomPoint :=
          (L.filter (!·.isRed)).map (fun p => ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩) ++
          (R_l.filter (·.isRed)).map (fun p => ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + wj⟩)
        let C3 : List DomPoint :=
          (L.filter (·.isRed)).map (fun p => ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩) ++
          (R_l.filter (!·.isRed)).map (fun p => ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩)
        have hperm_SG : SG.Perm (C0 ++ C1 ++ C2 ++ C3) :=
          perm_splitGroup_children par.topWeights d' G hm2 hG_d
        obtain ⟨hP0, hP1, hP2, hP3⟩ := filter_append4_subId hperm_SG
          (fun p hp => (List.mem_map.mp hp).elim fun q ⟨hq, h⟩ =>
            h ▸ congrArg (4 * ·) (hG_id q (List.mem_of_mem_take hq)))
          (fun p hp => (List.mem_map.mp hp).elim fun q ⟨hq, h⟩ =>
            h ▸ congrArg (4 * · + 1) (hG_id q (List.mem_of_mem_drop hq)))
          (splitCross_mem_subId hG_id (fun _ => rfl) (fun _ => rfl))
          (splitCross_mem_subId hG_id (fun _ => rfl) (fun _ => rfl))
        have hself_src {p : DomPoint} (hp : p ∈ C0 ∨ p ∈ C1) :
            ∃ q ∈ G, p.coords = q.coords ∧ p.acc = q.acc := by
          rcases hp with h | h <;>
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            exact ⟨q, by first | exact List.mem_of_mem_take hq | exact List.mem_of_mem_drop hq,
              rfl, rfl⟩
        have hC0_d : ∀ p ∈ C0, p.coords.length = d' + 1 := fun p hp =>
          (hself_src (.inl hp)).elim fun q hq => hq.2.1 ▸ hG_d q hq.1
        have hC1_d : ∀ p ∈ C1, p.coords.length = d' + 1 := fun p hp =>
          (hself_src (.inr hp)).elim fun q hq => hq.2.1 ▸ hG_d q hq.1
        have hC2_d : ∀ p ∈ C2, p.coords.length = d' :=
          splitCross_mem_length hG_d (fun _ => rfl) (fun _ => rfl)
        have hC3_d : ∀ p ∈ C3, p.coords.length = d' :=
          splitCross_mem_length hG_d (fun _ => rfl) (fun _ => rfl)
        set k := Nat.clog 2 G.length
        have hclog := clog_half_le hm2
        have hk1 : 1 ≤ k := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < G.length)
        have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
        have hRlen : R_l.length = G.length - mid := List.length_drop
        have hC0_len : C0.length = mid := (List.length_map _).trans hLlen
        have hC1_len : C1.length = G.length - mid := (List.length_map _).trans hRlen
        have hC23_len : C2.length + C3.length = G.length := by
          have hsum_rb (xs : List DomPoint) :
              (xs.filter fun p => !p.isRed).length + (xs.filter fun p => p.isRed).length =
                xs.length := by
            induction xs with
            | nil => rfl
            | cons p t ih =>
              rw [List.filter_cons, List.filter_cons, List.length_cons]
              cases p.isRed <;>
                simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] <;> omega
          have hLsum := hsum_rb L
          have hRsum := hsum_rb R_l
          simp only [C2, C3, List.length_append, List.length_map]
          omega
        have hC0_clog : Nat.clog 2 C0.length ≤ k - 1 := hC0_len ▸ hclog.1
        have hC1_clog : Nat.clog 2 C1.length ≤ k - 1 := hC1_len ▸ hclog.2
        have hC2_clog : Nat.clog 2 C2.length ≤ k :=
          Nat.clog_mono_right 2 (by omega : C2.length ≤ G.length)
        have hC3_clog : Nat.clog 2 C3.length ≤ k :=
          Nat.clog_mono_right 2 (by omega : C3.length ≤ G.length)
        have hSG_mem (p : DomPoint) (hp : p ∈ SG) : (p ∈ C0 ∨ p ∈ C1) ∨ (p ∈ C2 ∨ p ∈ C3) := by
          have := hperm_SG.subset hp
          simp only [List.mem_append] at this
          tauto
        have hcross_src {p : DomPoint} (hp : p ∈ C2 ∨ p ∈ C3) :
            ∃ q ∈ G, p.coords = q.coords.tail ∧ (p.acc = q.acc ∨ p.acc = q.acc + wj) := by
          rcases hp with h | h <;> rcases List.mem_append.mp h with h1 | h1 <;>
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
            refine ⟨q, ?_, rfl, by first | exact Or.inl rfl | exact Or.inr rfl⟩
            first | exact List.mem_of_mem_take (List.mem_filter.mp hq).1
                  | exact List.mem_of_mem_drop (List.mem_filter.mp hq).1
        have hd'_le_D0 : d' + 1 ≤ D₀ := hd0 ▸ hG_len p₀ hp₀_G
        refine ⟨fun p hp => ?_, fun p hp a ha => ?_, fun p hp => ?_, fun c hc4 => ?_, ?_⟩
        · rcases hSG_mem p hp with (h | h) | (h | h)
          · exact (hC0_d p h).trans_le hd'_le_D0
          · exact (hC1_d p h).trans_le hd'_le_D0
          · exact (hC2_d p h).trans_le (by omega)
          · exact (hC3_d p h).trans_le (by omega)
        · rcases hSG_mem p hp with h | h
          · obtain ⟨q, hq, hcs, _⟩ := hself_src h
            exact hG_coord q hq a (hcs ▸ ha)
          · obtain ⟨q, hq, hcs, _⟩ := hcross_src h
            exact hG_coord q hq a (List.mem_of_mem_tail (hcs ▸ ha))
        · rcases hSG_mem p hp with h | h
          · obtain ⟨q, hq, hcs, hacc⟩ := hself_src h
            rw [hcs, hacc]
            exact hG_acc q hq
          · obtain ⟨q, hq, hcs, hacc⟩ := hcross_src h
            have haccq := hG_acc q hq
            have htl : p.coords.length = d' := by
              rw [hcs, List.length_tail, hG_d q hq]
              rfl
            rw [hG_d q hq, sum_natAbs_take_succ] at haccq
            have htri := Int.natAbs_add_le q.acc wj
            dsimp only [wj] at htri
            rw [htl]
            rcases hacc with h0 | hw
            · rw [h0]
              omega
            · rw [hw]
              omega
        · have hchild {Gc Cc : List DomPoint} {dc : ℕ} (hP : Gc.Perm Cc)
              (hCd : ∀ p ∈ Cc, p.coords.length = dc)
              (hcb : Nat.clog 2 Cc.length + dc ≤ R - (t + 1)) :
              (∀ p ∈ Gc, ∀ q ∈ Gc, p.coords.length = q.coords.length) ∧
              (∀ p ∈ Gc, p.coords.length = 0 ∨
                Nat.clog 2 Gc.length + p.coords.length ≤ R - (t + 1)) :=
            ⟨fun p hp q hq => (hCd p (hP.subset hp)).trans (hCd q (hP.subset hq)).symm,
              fun p hp => Or.inr (hP.length_eq ▸ hCd p (hP.subset hp) ▸ hcb)⟩
          have hc4' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
          rcases hc4' with rfl | rfl | rfl | rfl
          · rw [Nat.add_zero]
            exact hchild hP0 hC0_d (by omega)
          · exact hchild hP1 hC1_d (by omega)
          · exact hchild hP2 hC2_d (by omega)
          · exact hchild hP3 hC3_d (by omega)
        · rw [groupPot_of_perm hP0 hC0_d, groupPot_of_perm hP1 hC1_d,
              groupPot_of_perm hP2 hC2_d, groupPot_of_perm hP3 hC3_d,
              show groupPot (p₀ :: restG) = G.length * potFactor k (d' + 1) by
                simp [groupPot, hG_nil, hd0, k]]
          have h0 := groupPot_mono_k (m := C0.length) (d := d' + 1) hC0_clog
          have h1 := groupPot_mono_k (m := C1.length) (d := d' + 1) hC1_clog
          have h2 := groupPot_mono_k (m := C2.length) (d := d') hC2_clog
          have h3 := groupPot_mono_k (m := C3.length) (d := d') hC3_clog
          have hpas := potFactor_pascal (k - 1) d'
          rw [Nat.sub_add_cancel hk1] at hpas
          have h01 : C0.length + C1.length = G.length := by omega
          nlinarith

/-- Preservation of `domPairCount`, `BentleyInv`, and `totalPot` across one `bentleyPass`. -/
private lemma bentleyPass_step_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ t : ℕ)
    (ht : t < R) (hbSub : 4 ^ t ≤ 2 ^ par.bSub)
    (hshift : 0 ≤ par.coordShift ∧ par.coordShift.toNat < 2 ^ par.bCoord)
    (pts : List DomPoint) (hinv : BentleyInv par R A D₀ t pts) :
    domPairCount par.topWeights P (bentleyPass par pts) = domPairCount par.topWeights P pts ∧
      BentleyInv par R A D₀ (t + 1) (bentleyPass par pts) ∧
      totalPot (4 ^ (t + 1)) (bentleyPass par pts) ≤ totalPot (4 ^ t) pts := by
  have hc_both : ∀ p ∈ pts, 0 ≤ p.coords.headD 0 + par.coordShift ∧
      (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord := fun p hp => by
    cases hpc : p.coords with
    | nil => simpa only [List.headD_nil, zero_add] using hshift
    | cons a _ => exact hinv.hcoord p hp a (hpc ▸ List.mem_cons_self ..)
  let grp (id : ℕ) : List DomPoint := sortGroup par (pts.filter fun p => p.subId == id)
  have hpass_4t : bentleyPass par pts =
      (List.range (4 ^ t)).flatMap fun id => splitGroup par.topWeights (grp id) := by
    rw [bentleyPass_eq_flatMap_splitGroup par pts (fun p hp => (hinv.hsub p hp).trans_le hbSub)
      (fun p hp => (hc_both p hp).2)]
    rw [show 2 ^ par.bSub = 4 ^ t + (2 ^ par.bSub - 4 ^ t) by omega, List.range_add,
      List.flatMap_append]
    have hrest : (((List.range (2 ^ par.bSub - 4 ^ t)).map (4 ^ t + ·)).flatMap
        fun id => splitGroup par.topWeights (grp id)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun id hid => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hid
        have hf : (pts.filter fun p => p.subId == 4 ^ t + k) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by
            have := hinv.hsub p hp
            simp only [beq_iff_eq]
            omega
        rw [show grp (4 ^ t + k) = [] by
          unfold grp sortGroup
          rw [hf]
          exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]
        rfl
    rw [hrest, List.append_nil]
  have hgrp_perm (id : ℕ) : (grp id).Perm (pts.filter fun p => p.subId == id) :=
    perm_sortGroup par _ fun p hp => (hc_both p (List.mem_filter.mp hp).1).2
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
        rcases List.mem_append.mp hp with h1 | h2
        · have hqid := hxs q (List.mem_cons_self ..)
          dsimp only [splitEmit] at h1
          cases hqc : q.coords with
          | nil =>
            rw [hqc] at h1
            simp only [List.mem_singleton] at h1
            subst h1
            dsimp only
            omega
          | cons a rest =>
            rw [hqc] at h1
            split_ifs at h1 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            all_goals rcases h1 with rfl | rfl
            all_goals
              dsimp only
              omega
        · exact ih (pos + 1) (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) h2
    exact hgo 0 (grp id) (hgrp_id id)
  have hpts_perm : pts.Perm ((List.range (4 ^ t)).flatMap grp) := by
    have hfm : ∀ xs : List ℕ, (xs.flatMap grp).Perm
        (xs.flatMap fun id => pts.filter fun p => p.subId == id) := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl _
      | cons id xs ih =>
        simp only [List.flatMap_cons]
        exact (hgrp_perm id).append ih
    exact ((hfm (List.range (4 ^ t))).trans (perm_flatMap_range_filter_subId hinv.hsub)).symm
  have hcount_eq : domPairCount par.topWeights P (bentleyPass par pts) =
      domPairCount par.topWeights P pts := by
    rw [hpass_4t, domPairCount_perm par.topWeights P hpts_perm,
        domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t))
          (fun id => splitGroup par.topWeights (grp id))
          (fun i j hi hj hne p hp q hq => by
            have hi' := hsg_mem_id (List.range (4 ^ t))[i] p hp
            have hj' := hsg_mem_id (List.range (4 ^ t))[j] q hq
            simp only [List.getElem_range] at hi' hj'
            omega),
        domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t)) grp
          (fun i j hi hj hne p hp q hq => by
            rw [hgrp_id _ p hp, hgrp_id _ q hq]
            simp only [List.getElem_range]
            exact hne)]
    refine congrArg List.sum (List.map_congr_left fun id _ => ?_)
    cases hge : grp id with
    | nil => simp [splitGroup, splitGroupGo, domPairCount]
    | cons p₀ rest =>
      have hp₀ : p₀ ∈ grp id := hge ▸ List.mem_cons_self ..
      have hdim : ∀ p ∈ grp id, p.coords.length = p₀.coords.length := fun p hp =>
        hinv.hunif p (hgrp_mem id p hp) p₀ (hgrp_mem id p₀ hp₀)
          ((hgrp_id id p hp).trans (hgrp_id id p₀ hp₀).symm)
      have hsort := sortGroup_sorted par (pts.filter fun p => p.subId == id)
        (fun p hp => (hc_both p (List.mem_filter.mp hp).1).1)
        (fun p hp => (hc_both p (List.mem_filter.mp hp).1).2)
      rw [← hge]
      exact domPairCount_splitGroup_eq par.topWeights P id p₀.coords.length (grp id)
        (hgrp_id id) hdim hsort
  have hfilter_pass (id : ℕ) (hid : id < 4 ^ t) (c : ℕ) (hc4 : c < 4) :
      ((bentleyPass par pts).filter fun p => p.subId == 4 * id + c) =
        (splitGroup par.topWeights (grp id)).filter fun p => p.subId == 4 * id + c := by
    rw [hpass_4t, List.filter_flatMap,
      List.flatMap_congr
        (g := fun k => if k = id then
          (splitGroup par.topWeights (grp k)).filter fun p => p.subId == 4 * id + c else [])
        fun k _ => by
          by_cases hki : k = id
          · simp only [hki, ↓reduceIte]
          · simp only [hki, ↓reduceIte]
            exact List.filter_eq_nil_iff.mpr fun p hp => by
              have hb := hsg_mem_id k p hp
              simp only [beq_iff_eq]
              omega,
      flatMap_ite_eq, list_range_filter_unique hid (fun k => decide (k = id))
        (by simp) (fun j _ hne => by simp [hne]), List.flatMap_singleton]
  have hgroup_props (id : ℕ) (hid : id < 4 ^ t) :=
    splitGroup_step_props par R A D₀ t id ht (grp id) (hgrp_id id)
      (fun p hp => hinv.hlen p (hgrp_mem id p hp))
      (fun p hp a ha => hinv.hcoord p (hgrp_mem id p hp) a ha)
      (fun p hp => hinv.hacc p (hgrp_mem id p hp))
      (fun p hp q hq => hinv.hunif p (hgrp_mem id p hp) q (hgrp_mem id q hq)
        ((hgrp_id id p hp).trans (hgrp_id id q hq).symm))
      (fun p hp => by
        rw [(hgrp_perm id).length_eq]
        exact hinv.hbud id hid p ((hgrp_perm id).subset hp))
  have hmem_pass {p : DomPoint} (hp : p ∈ bentleyPass par pts) :
      ∃ id < 4 ^ t, p ∈ splitGroup par.topWeights (grp id) := by
    rw [hpass_4t] at hp
    obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp hp
    exact ⟨id, List.mem_range.mp hid, hpsg⟩
  have hinv_next : BentleyInv par R A D₀ (t + 1) (bentleyPass par pts) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp a ha => ?_, fun p hp => ?_,
      fun p hp q hq heq => ?_, fun id' hid' p hp => ?_⟩
    · obtain ⟨id, hid, hpsg⟩ := hmem_pass hp
      have hb := hsg_mem_id id p hpsg
      rw [pow_succ]
      omega
    · obtain ⟨id, hid, hpsg⟩ := hmem_pass hp
      exact (hgroup_props id hid).1 p hpsg
    · obtain ⟨id, hid, hpsg⟩ := hmem_pass hp
      exact (hgroup_props id hid).2.1 p hpsg a ha
    · obtain ⟨id, hid, hpsg⟩ := hmem_pass hp
      exact (hgroup_props id hid).2.2.1 p hpsg
    · obtain ⟨id, hid, hpsg⟩ := hmem_pass hp
      have hpid := hsg_mem_id id p hpsg
      set c := p.subId - 4 * id
      have hc4 : c < 4 := by omega
      have hpid_eq : p.subId = 4 * id + c := by omega
      have hfilt := hfilter_pass id hid c hc4
      refine ((hgroup_props id hid).2.2.2.1 c hc4).1 p ?_ q ?_
      · rw [← hfilt]
        exact List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr hpid_eq⟩
      · rw [← hfilt]
        exact List.mem_filter.mpr ⟨hq, beq_iff_eq.mpr (heq.symm.trans hpid_eq)⟩
    · have hdiv_lt : id' / 4 < 4 ^ t := by
        rw [pow_succ] at hid'
        omega
      have hmod_lt : id' % 4 < 4 := Nat.mod_lt _ (by decide)
      have hdecomp : 4 * (id' / 4) + id' % 4 = id' := Nat.div_add_mod id' 4
      have hfilt := hfilter_pass (id' / 4) hdiv_lt (id' % 4) hmod_lt
      rw [hdecomp] at hfilt
      have hp' : p ∈ (splitGroup par.topWeights (grp (id' / 4))).filter
          fun p => p.subId == 4 * (id' / 4) + id' % 4 := by
        rw [hdecomp, ← hfilt]
        exact hp
      have hres := ((hgroup_props (id' / 4) hdiv_lt).2.2.2.1 (id' % 4) hmod_lt).2 p hp'
      rwa [hdecomp, ← hfilt] at hres
  have hpot_next : totalPot (4 ^ (t + 1)) (bentleyPass par pts) ≤ totalPot (4 ^ t) pts := by
    unfold totalPot
    rw [pow_succ, list_range_mul, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
    refine List.sum_le_sum fun id hid => ?_
    have hid_lt : id < 4 ^ t := List.mem_range.mp hid
    have hrange4 : (List.range 4).map (id * 4 + ·) =
        [4 * id, 4 * id + 1, 4 * id + 2, 4 * id + 3] := by
      change [id * 4 + 0, id * 4 + 1, id * 4 + 2, id * 4 + 3] = _
      rw [add_zero, Nat.mul_comm id 4]
    dsimp only [Function.comp_apply]
    rw [hrange4]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show 4 * id = 4 * id + 0 by omega, hfilter_pass id hid_lt 0 (by decide),
        hfilter_pass id hid_lt 1 (by decide), hfilter_pass id hid_lt 2 (by decide),
        hfilter_pass id hid_lt 3 (by decide), Nat.add_zero]
    have hgrp_pot_eq : groupPot (grp id) = groupPot (pts.filter fun p => p.subId == id) := by
      cases hg : pts.filter fun p => p.subId == id with
      | nil => rw [((hgrp_perm id).trans (by rw [hg])).eq_nil]
      | cons q rest =>
        have hq_mem : q ∈ pts.filter fun p => p.subId == id := hg ▸ List.mem_cons_self ..
        have hdim_f : ∀ p ∈ pts.filter fun p => p.subId == id, p.coords.length = q.coords.length :=
          fun p hp => hinv.hunif p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq_mem).1
            ((beq_iff_eq.mp (List.mem_filter.mp hp).2).trans
              (beq_iff_eq.mp (List.mem_filter.mp hq_mem).2).symm)
        rw [groupPot_of_perm (hgrp_perm id) hdim_f]
        simp [groupPot, hg]
    have h4 := (hgroup_props id hid_lt).2.2.2.2
    rw [← hgrp_pot_eq]
    omega
  exact ⟨hcount_eq, hinv_next, hpot_next⟩

/-- Multi-round Bentley dominance invariant across all `t ≤ R` iterations. -/
lemma bentleyPass_iterate_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ : ℕ)
    (hbSub : 4 ^ (R - 1) ≤ 2 ^ par.bSub)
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
    have h4t : 4 ^ t ≤ 2 ^ par.bSub :=
      (Nat.pow_le_pow_right (by omega) (by omega : t ≤ R - 1)).trans hbSub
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
    rw [hpp, zero_add, List.sum_map_add, ← hih]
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
  have hcs : (encList encIntBin p.coords).length ≤ D * (2 * Bcoord + 3) := by
    have h1 := length_encList_le encIntBin p.coords (b := Bcoord + 1) fun c hcm => by
      rw [length_encIntBin]
      have := hc c hcm
      omega
    exact h1.trans (Nat.mul_le_mul hlen (by omega))
  have hcs' : 2 * (encList encIntBin p.coords).length ≤ 10 * D * (2 * Bcoord + 3) := by nlinarith
  have hnat : (encNat p.subId).length = p.subId.size := by simp [Nat.size_eq_bits_len]
  have hint : (encIntBin p.acc).length = p.acc.natAbs.size + 1 := length_encIntBin p.acc
  have hbool := encBool_length_le_two p.isRed
  enc_len [encDomPoint_apply, encDomPointFields]

/-- Encoded bit-length bound for `DomPassParams`. -/
lemma length_encDomPassParams_le (par : DomPassParams) :
    (encDomPassParams par).length ≤
      2 * (encList encIntBin par.topWeights).length + 2 * par.bSub + 2 * par.bCoord +
        par.coordShift.natAbs.size + 10 := by
  enc_len [encDomPassParams_apply, encDomPassParamsFields, length_encIntBin]

private theorem computableInPolyTime_domSortKeyItem :
    ComputableInPolyTime (fun q : DomPassParams × DomPoint => (domSortKey q.1 q.2, q.2))
      (encProd encDomPassParams encDomPoint) (encProd encBits encDomPoint) := by
  polytime [domSortKey]

private theorem computableInPolyTime_hdrItem :
    ComputableInPolyTime
      (fun r : ℕ × (ℕ × ℕ) =>
        (false :: BitString.lowBits r.1 r.2.1, (Sum.inl r.2.2 : Sum ℕ DomPoint)))
      (encProd encUnary (encProd encNat encNat))
      (encProd encBits (encSum encNat encDomPoint)) := by
  polytime

private theorem computableInPolyTime_ptItem :
    ComputableInPolyTime
      (fun r : ℕ × DomPoint =>
        (true :: BitString.lowBits r.1 r.2.subId, (Sum.inr r.2 : Sum ℕ DomPoint)))
      (encProd encUnary encDomPoint) (encProd encBits (encSum encNat encDomPoint)) := by
  polytime

private theorem computableInPolyTime_oneAddBSub :
    ComputableInPolyTime (fun par : DomPassParams => 1 + par.bSub)
      encDomPassParams encNat := by
  polytime

private theorem computableInPolyTime_runLenNext :
    ComputableInPolyTime (fun q : RunLenState × Option DomPoint => runLenNext q.1 q.2)
      (encProd encRunLenState (encOption encDomPoint)) encRunLenState := by
  have h : ComputableInPolyTime
      (fun q : RunLenState × Option DomPoint =>
        Option.elim q.2 (⟨false, 0, 0⟩ : RunLenState) fun p =>
          if q.1.hasCur && (p.subId == q.1.curId) then ⟨true, q.1.curId, q.1.curCnt + 1⟩
          else ⟨true, p.subId, 1⟩)
      (encProd encRunLenState (encOption encDomPoint)) encRunLenState := by
    polytime
  exact h.of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

private theorem computableInPolyTime_runLenEmit :
    ComputableInPolyTime (fun q : RunLenState × Option DomPoint => runLenEmit q.1 q.2)
      (encProd encRunLenState (encOption encDomPoint)) (encList (encProd encNat encNat)) := by
  have h : ComputableInPolyTime
      (fun q : RunLenState × Option DomPoint =>
        Option.elim q.2 (if q.1.hasCur then [(q.1.curId, q.1.curCnt)] else []) fun p =>
          if q.1.hasCur && (p.subId == q.1.curId) then []
          else if q.1.hasCur then [(q.1.curId, q.1.curCnt)] else [])
      (encProd encRunLenState (encOption encDomPoint)) (encList (encProd encNat encNat)) := by
    polytime
  exact h.of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

private theorem computableInPolyTime_splitNextPair :
    ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => (q.1.1, splitNext q.1.2 q.2))
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encProd (encList encIntBin) encSplitState) := by
  have h : ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint =>
        (q.1.1, Sum.elim (fun len => (⟨len, 0⟩ : SplitState))
          (fun _ => ⟨q.1.2.curLen, q.1.2.pos + 1⟩) q.2))
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encProd (encList encIntBin) encSplitState) := by
    polytime
  exact h.of_enc_eq fun ⟨⟨_, _⟩, x⟩ => by cases x <;> rfl

private theorem computableInPolyTime_splitEmitPair :
    ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => splitEmit q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encList encDomPoint) := by
  let encQ := encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint)
  let encR := encProd encQ encDomPoint
  have hmid : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        decide (r.1.1.2.pos < r.1.1.2.curLen >>> 1)) encR encBool :=
    binary_lt' (by polytime) (binary_shiftRight' (by polytime) (const 1))
  have hle1 : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        decide (r.1.1.2.curLen ≤ 1)) encR encBool :=
    binary_le' (by polytime) (const 1)
  have hidx : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        (r.1.1.1, r.2.coords.tail.length)) encR (encProd (encList encIntBin) encUnary) := by
    polytime
  have hwj : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        r.1.1.1.getD r.2.coords.tail.length 0) encR encIntBin :=
    (listGetD (encA := encIntBin) (encL := encList encIntBin) (0 : ℤ)).comp hidx
  have hisRed : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint => r.2.isRed) encR encBool := by
    polytime
  have hpt1 : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        (⟨4 * r.2.subId + 1, true, r.2.coords, r.2.acc⟩ : DomPoint)) encR encDomPoint := by
    polytime
  let gR (q : (List ℤ × SplitState) × Sum ℕ DomPoint) (p : DomPoint) : List DomPoint :=
    if p.coords.isEmpty then [⟨4 * p.subId, p.isRed, [], p.acc⟩]
    else if decide (q.1.2.curLen ≤ 1) then []
    else if decide (q.1.2.pos < q.1.2.curLen >>> 1) then
      if p.isRed then
        [⟨4 * p.subId, true, p.coords, p.acc⟩, ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩]
      else
        [⟨4 * p.subId, false, p.coords, p.acc⟩, ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩]
    else if p.isRed then
      [⟨4 * p.subId + 1, true, p.coords, p.acc⟩,
       ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + q.1.1.getD p.coords.tail.length 0⟩]
    else
      [⟨4 * p.subId + 1, false, p.coords, p.acc⟩, ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩]
  have hright : ComputableInPolyTime (fun r => gR r.1 r.2) encR (encList encDomPoint) := by
    refine ((listIsEmpty' encIntBin).comp (by polytime)).ite' (by polytime)
      (hle1.ite' (by polytime)
        (hmid.ite'
          (hisRed.ite' (by polytime) (by polytime))
          (hisRed.ite'
            (hpt1.cons'
              ((encDomPoint_mk_polyTime (by polytime) (by polytime) (by polytime)
                (intBin_add' (by polytime) hwj)).cons' (const [])))
            (by polytime))))
  have h := (ComputableInPolyTime.snd (encProd (encList encIntBin) encSplitState)
      (encSum encNat encDomPoint)).sumElimWithInput (left := fun _ _ => []) (right := gR)
      (const ([] : List DomPoint)) hright
  refine h.of_enc_eq fun ⟨⟨tw, st⟩, x⟩ => congrArg (encList encDomPoint) ?_
  cases x with
  | inl _ => rfl
  | inr p =>
    simp only [Sum.elim_inr, gR, splitEmit]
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
  have h : ComputableInPolyTime
      (fun q : LeafTallyState × Option DomPoint =>
        Option.elim q.2 q.1 fun p => leafTallyStep q.1 p)
      (encProd encLeafTallyState (encOption encDomPoint)) encLeafTallyState := by
    polytime [leafTallyStep]
  exact h.of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

private theorem computableInPolyTime_leafTallyEmitOpt :
    ComputableInPolyTime
      (fun q : LeafTallyState × Option DomPoint =>
        match q.2 with | some _ => [] | none => [q.1.total])
      (encProd encLeafTallyState (encOption encDomPoint)) (encList encNat) := by
  have h : ComputableInPolyTime
      (fun q : LeafTallyState × Option DomPoint => Option.elim q.2 [q.1.total] fun _ => [])
      (encProd encLeafTallyState (encOption encDomPoint)) (encList encNat) := by
    polytime
  exact h.of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

private lemma runLen_step_bounds (st : RunLenState) (x : Option DomPoint) :
    (runLenEmit st x).length ≤ 1 ∧
    (∀ q ∈ runLenEmit st x, q = (st.curId, st.curCnt)) ∧
    ((runLenNext st x).curId = 0 ∨ (runLenNext st x).curId = st.curId ∨
      ∃ p, x = some p ∧ (runLenNext st x).curId = p.subId) ∧
    (runLenNext st x).curCnt ≤ st.curCnt + 1 := by
  cases x with
  | none =>
    dsimp only [runLenEmit, runLenNext]
    split_ifs <;> simp
  | some p =>
    dsimp only [runLenEmit, runLenNext]
    split_ifs <;> simp

private lemma computeRunLengths_go_bounds (xs : List (Option DomPoint)) (st : RunLenState) :
    (computeRunLengths.go st xs).length ≤ xs.length ∧
    (∀ q ∈ computeRunLengths.go st xs,
      (q.1 = 0 ∨ q.1 = st.curId ∨ ∃ p, some p ∈ xs ∧ q.1 = p.subId) ∧
      q.2 ≤ st.curCnt + xs.length) ∧
    ((xs.foldl runLenNext st).curId = 0 ∨ (xs.foldl runLenNext st).curId = st.curId ∨
      ∃ p, some p ∈ xs ∧ (xs.foldl runLenNext st).curId = p.subId) ∧
    (xs.foldl runLenNext st).curCnt ≤ st.curCnt + xs.length := by
  induction xs generalizing st with
  | nil => simp [computeRunLengths.go]
  | cons x xs ih =>
    obtain ⟨heLen, heMem, hnId, hnCnt⟩ := runLen_step_bounds st x
    obtain ⟨hgLen, hgMem, hfId, hfCnt⟩ := ih (runLenNext st x)
    have hlift {v : ℕ} (hv : v = 0 ∨ v = (runLenNext st x).curId ∨
        ∃ p, some p ∈ xs ∧ v = p.subId) :
        v = 0 ∨ v = st.curId ∨ ∃ p, some p ∈ x :: xs ∧ v = p.subId := by
      rcases hv with rfl | rfl | ⟨p, hp, rfl⟩
      · exact Or.inl rfl
      · rcases hnId with h0 | hst | ⟨p, rfl, hp⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hst)
        · exact Or.inr (Or.inr ⟨p, List.mem_cons_self .., hp⟩)
      · exact Or.inr (Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)
    refine ⟨?_, ?_, hlift hfId, by simp only [List.foldl_cons, List.length_cons]; omega⟩
    · simp only [computeRunLengths.go, List.length_append, List.length_cons]
      omega
    · intro q hq
      rw [computeRunLengths.go, List.mem_append] at hq
      rcases hq with h1 | h2
      · rw [heMem q h1]
        exact ⟨Or.inr (Or.inl rfl), by simp⟩
      · obtain ⟨hq1, hq2⟩ := hgMem q h2
        exact ⟨hlift hq1, by simp only [List.length_cons]; omega⟩

private lemma computeRunLengths_bounds (pts : List DomPoint) :
    (computeRunLengths pts).length ≤ pts.length + 1 ∧
      ∀ q ∈ computeRunLengths pts,
        q.1 ≤ listMax (fun p => p.subId) pts ∧ q.2 ≤ pts.length + 1 := by
  obtain ⟨hlen, hmem, _, _⟩ := computeRunLengths_go_bounds (pts.map some ++ [none]) ⟨false, 0, 0⟩
  simp only [List.length_append, List.length_map, List.length_singleton, zero_add] at hlen hmem
  refine ⟨hlen, fun q hq => ?_⟩
  obtain ⟨hq1, hq2⟩ := hmem q hq
  refine ⟨?_, hq2⟩
  rcases hq1 with h0 | h0 | ⟨p, hp, h0⟩
  · rw [h0]; exact Nat.zero_le _
  · rw [h0]; exact Nat.zero_le _
  · rw [h0]
    rcases List.mem_append.mp hp with h1 | h1
    · obtain ⟨r, hr, heq⟩ := List.mem_map.mp h1
      cases heq
      exact le_listMax (f := fun p => p.subId) hr
    · simp at h1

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
    · rw [Nat.max_eq_right hle]
      exact ih.trans (Nat.le_max_right _ _)
    · rw [Nat.max_eq_left hle]
      exact h1.trans (Nat.le_max_left _ _)

private lemma listMax_appendNone_le (pts : List DomPoint) :
    listMax (fun o => (encOption encDomPoint o).length) (pts.map some ++ [none]) ≤
      listMax (fun p => (encDomPoint p).length) pts + 1 := by
  refine listMax_le fun o ho => ?_
  rcases List.mem_append.mp ho with h1 | h1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
    rw [encOption_some, List.length_cons]
    exact Nat.add_le_add_right (le_listMax (f := fun r => (encDomPoint r).length) hp) 1
  · simp only [List.mem_singleton] at h1
    subst h1
    simp [encOption_none]

private lemma size_appendNone_le (pts : List DomPoint) :
    Nat.size ((pts.map some ++ [none]).length + 1) ≤ Nat.size (pts.length + 1) + 2 := by
  simp only [List.length_append, List.length_map, List.length_singleton]
  have h1 : pts.length + 1 + 1 ≤ 2 * (pts.length + 1) := by omega
  have h2 := (Nat.size_le_size h1).trans (Nat.size_mul_le 2 (pts.length + 1))
  have h3 : (2 : ℕ).size = 2 := by decide
  omega

private theorem computableInO_appendNoneStreamFold {σ β : Type}
    (encσ : σ ↪ List Bool) (encB : β ↪ List Bool) (init : σ)
    {g : σ × List (Option DomPoint) → List β}
    {lMax : σ × List (Option DomPoint) → ℕ} {df C : ℕ}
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
  obtain ⟨dm, hm⟩ := ComputableInO.streamMap (f := Option.some (α := DomPoint))
    (optionSome encDomPoint)
  have hprep := (ComputableInO.constZero (encMid := encσ) init).prod
    (ComputableInO.snoc'.comp (hm.prod
      (ComputableInO.constZero (encMid := encOption encDomPoint) (none : Option DomPoint))))
  let W (pts : List DomPoint) :=
    listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1)
  let D := max (max dm df) 2
  have hD1 : 1 ≤ D := by omega
  have hbox_to_target (u : List DomPoint → ℕ)
      (hu : u ≼ fun pts => linearPolyBox 0 pts.length (W pts) D) :
      u ≼ fun pts => (pts.length + 1) * (W pts + 1) ^ D := by
    simpa only [linearPolyBox, zero_add] using hu
  have hlen_dom : (fun pts => (encList encDomPoint pts).length) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    BigOLe.encList_linearPolyBox encDomPoint (BigOLe.refl _)
      ⟨1, fun pts p hp => by
        have := le_listMax (f := fun r => (encDomPoint r).length) hp
        dsimp only [W]
        omega⟩ hD1
  have hlen_some : (fun pts => (encList (encOption encDomPoint) (pts.map some)).length) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    BigOLe.encList_linearPolyBox (encOption encDomPoint)
      (BigOLe.of_le fun pts => by simp)
      ⟨1, fun pts o ho => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
        have := le_listMax (f := fun r => (encDomPoint r).length) hp
        rw [encOption_some, List.length_cons]
        dsimp only [W]
        omega⟩ hD1
  have hlen_opt : (fun pts => (encList (encOption encDomPoint) (pts.map some ++ [none])).length) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    BigOLe.encList_linearPolyBox (encOption encDomPoint)
      ⟨2, fun pts => by simp⟩
      ⟨1, fun pts o ho => by
        have h1 := (le_listMax (f := fun r => (encOption encDomPoint r).length) ho).trans
          (listMax_appendNone_le pts)
        dsimp only [W]
        omega⟩ hD1
  have hlen_st : (fun pts =>
      (encStateStream encσ (encOption encDomPoint) (init, pts.map some ++ [none])).length) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    (BigOLe.of_le fun pts => by
      change (encProd encσ (encList (encOption encDomPoint)) _).length ≤ _
      rw [length_encProd]).trans
      ((BigOLe.const (2 * (encσ init).length + 1) _).add hlen_opt)
  have hlmax_W : (fun pts => lMax (init, pts.map some ++ [none]) + 1) ≼ W :=
    ⟨C, fun pts => hlmax pts⟩
  have hlen_n : (fun pts : List DomPoint => (pts.map some ++ [none]).length + 1) ≼ List.length :=
    ⟨2, fun pts => by simp⟩
  have hmul_dm : (fun pts : List DomPoint =>
      (pts.length + 1) * (listMax (fun p => (encDomPoint p).length) pts + 1) ^ dm) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    BigOLe.mul_pow_linearPolyBox ⟨1, fun _ => by dsimp only; omega⟩
      ⟨1, fun pts => by dsimp only [W]; omega⟩ (by dsimp only [D]; omega)
  have hmul_df : (fun pts : List DomPoint =>
      ((pts.map some ++ [none]).length + 1) * (lMax (init, pts.map some ++ [none]) + 1) ^ df) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    BigOLe.mul_pow_linearPolyBox hlen_n hlmax_W (by dsimp only [D]; omega)
  have hpow_df : (fun pts : List DomPoint => (lMax (init, pts.map some ++ [none]) + 1) ^ df) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    BigOLe.pow_linearPolyBox hlmax_W (by dsimp only [D]; omega)
  have hmul_B : (fun pts : List DomPoint =>
      ((pts.map some ++ [none]).length + 1) * (lMax (init, pts.map some ++ [none]) + 1)) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D :=
    BigOLe.mul_linearPolyBox hlen_n hlmax_W hD1
  have hprep_bnd : (fun pts : List DomPoint =>
      (encList encDomPoint pts).length +
        ((encList encDomPoint pts).length +
          (pts.length + 1) * (listMax (fun p => (encDomPoint p).length) pts + 1) ^ dm +
          (encList encDomPoint pts).length +
          ((encProd (encList (encOption encDomPoint)) (encOption encDomPoint)
            (pts.map some, none)).length))) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) D := by
    have hpair : (fun pts : List DomPoint =>
        (encProd (encList (encOption encDomPoint)) (encOption encDomPoint)
          (pts.map some, none)).length) ≼
        fun pts => linearPolyBox 0 pts.length (W pts) D :=
      (BigOLe.of_le fun pts => by rw [length_encProd]).trans
        (((BigOLe.const_mul 2 hlen_some).add (BigOLe.const 1 _)).add
          (BigOLe.const (encOption encDomPoint none).length _))
    exact hlen_dom.add (((hlen_dom.add hmul_dm).add hlen_dom).add hpair)
  refine ⟨D, by dsimp only [D]; omega,
    ((hsf.comp hprep).of_enc_eq fun _ => rfl).weaken
      (hbox_to_target _ (hprep_bnd.add (hlen_st.add hmul_df)))
      (hbox_to_target _
        ((BigOLe.of_le fun pts => by
            dsimp only [Function.comp_apply]
            omega).trans (hprep_bnd.add (hpow_df.add hmul_B))))⟩

private theorem computableInO_computeRunLengths :
    ∃ d, ComputableInO computeRunLengths (encList encDomPoint) (encList (encProd encNat encNat))
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d) := by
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
  have hid_sz_of_mem {xs : List (Option DomPoint)} {st : RunLenState} {v : ℕ}
      (hv : v = 0 ∨ v = st.curId ∨ ∃ p, some p ∈ xs ∧ v = p.subId) :
      v.size ≤
        (encRunLenState st).length + listMax (fun o => (encOption encDomPoint o).length) xs := by
    rcases hv with rfl | rfl | ⟨p, hp, rfl⟩
    · simp
    · have h := encRunLenState_curId_length_le st
      simp only [encNat_apply, Nat.size_eq_bits_len] at h
      omega
    · have h1 : p.subId.size ≤ (encOption encDomPoint (some p)).length := by
        rw [encOption_some, List.length_cons]
        exact (subId_size_le_encDomPoint p).trans (Nat.le_succ _)
      have h2 := le_listMax (f := fun o => (encOption encDomPoint o).length) hp
      omega
  have hcnt_sz_of_le {q : RunLenState × List (Option DomPoint)} {c : ℕ}
      (hc : c ≤ q.1.curCnt + q.2.length) :
      c.size ≤ (encRunLenState q.1).length + Nat.size (q.2.length + 1) + 1 := by
    have hst := encRunLenState_curCnt_length_le q.1
    simp only [encNat_apply, Nat.size_eq_bits_len] at hst
    have ha := (Nat.size_le_size hc).trans (Nat.size_add_le_max q.1.curCnt q.2.length)
    have hq2 := Nat.size_le_size (by omega : q.2.length ≤ q.2.length + 1)
    omega
  have hstate_le (q : RunLenState × List (Option DomPoint)) (j : ℕ) (_ : j ≤ q.2.length) :
      (encRunLenState (streamState q.1
        (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2) q.2 j)).length ≤
      1 * (lMaxSt q + 1) := by
    obtain ⟨_, _, hfId, hfCnt⟩ := computeRunLengths_go_bounds (q.2.take j) q.1
    set s := streamState q.1 (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2) q.2 j
    have hs_eq : s = (q.2.take j).foldl runLenNext q.1 := rfl
    have htk_max : listMax (fun o => (encOption encDomPoint o).length) (q.2.take j) ≤
        listMax (fun o => (encOption encDomPoint o).length) q.2 :=
      listMax_le fun o ho => le_listMax (f := fun o => (encOption encDomPoint o).length)
        (List.mem_of_mem_take ho)
    have htk_len : (q.2.take j).length ≤ q.2.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    have hid := (hid_sz_of_mem (hs_eq ▸ hfId)).trans (Nat.add_le_add_left htk_max _)
    have hcnt := hcnt_sz_of_le (q := q) ((hs_eq ▸ hfCnt).trans (by omega))
    have hb := encBool_length_le_two s.hasCur
    have hn1 : (encNat s.curId).length = s.curId.size := by simp [Nat.size_eq_bits_len]
    have hn2 : (encNat s.curCnt).length = s.curCnt.size := by simp [Nat.size_eq_bits_len]
    have hs_len : (encRunLenState s).length ≤ 2 * s.curId.size + s.curCnt.size + 6 := by
      enc_len [encRunLenState_apply, encRunLenStateFields]
    dsimp only [lMaxSt]
    omega
  have hout_le (q : RunLenState × List (Option DomPoint)) :
      (encList (encProd encNat encNat) (goFn q)).length ≤
        (q.2.length + 1) * (4 * lMaxSt q + 4) := by
    obtain ⟨hba, hbb, _, _⟩ := computeRunLengths_go_bounds q.2 q.1
    have hitem : ∀ p ∈ goFn q, (encProd encNat encNat p).length ≤ 2 * lMaxSt q := fun p hp => by
      obtain ⟨ha, hb⟩ := hbb p hp
      have h1 := hid_sz_of_mem ha
      have h2 := hcnt_sz_of_le hb
      have hn1 : (encNat p.1).length = p.1.size := by simp [Nat.size_eq_bits_len]
      have hn2 : (encNat p.2).length = p.2.size := by simp [Nat.size_eq_bits_len]
      enc_len [lMaxSt]
    exact (length_encList_le (encProd encNat encNat) (goFn q) hitem).trans
      (Nat.mul_le_mul (hba.trans (Nat.le_succ _)) (by omega))
  obtain ⟨df, hsf⟩ := ComputableInO.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_runLenNext computableInPolyTime_runLenEmit hgo_emit
    (lMax := lMaxSt) (B := fun q => (q.2.length + 1) * (lMaxSt q + 1)) 1 hstate_le
    (fun q j hj => by
      have h := le_listMax (f := fun o => (encOption encDomPoint o).length) (List.getElem_mem hj)
      dsimp only [lMaxSt]
      omega)
    ⟨8, fun q => (hout_le q).trans (by nlinarith)⟩
  obtain ⟨D, _, hD⟩ := computableInO_appendNoneStreamFold encRunLenState (encProd encNat encNat)
    (⟨false, 0, 0⟩ : RunLenState) (C := 150) hsf fun pts => by
      dsimp only [lMaxSt]
      have hopt := listMax_appendNone_le pts
      have hsz := size_appendNone_le pts
      have hst0 : (encRunLenState ⟨false, 0, 0⟩).length ≤ 10 := by decide
      omega
  exact ⟨D, hD.of_enc_eq fun _ => rfl⟩

private lemma splitEmit_item_bound (tw : List ℤ) (st : SplitState) (x : Sum ℕ DomPoint) :
    (splitEmit tw st x).length ≤ 2 ∧
    ∀ p ∈ splitEmit tw st x, (encDomPoint p).length ≤
      2 * (encList encIntBin tw).length + 6 * (encSum encNat encDomPoint x).length + 30 := by
  cases x with
  | inl _ => simp [splitEmit]
  | inr pt =>
    have hpt_enc : (encDomPoint pt).length ≤ (encSum encNat encDomPoint (.inr pt)).length := by
      enc_len
    have hsub_pt : pt.subId.size ≤ (encDomPoint pt).length := subId_size_le_encDomPoint pt
    have hacc_pt : pt.acc.natAbs.size + 1 ≤ (encDomPoint pt).length := by
      have := encDomPoint_acc_length_le pt
      rw [length_encIntBin] at this
      exact this
    have hcs_pt : (encList encIntBin pt.coords).length ≤ (encDomPoint pt).length :=
      encDomPoint_coords_length_le pt
    have h4s (c : ℕ) (hc : c ≤ 3) : (4 * pt.subId + c).size ≤ pt.subId.size + 4 := by
      have h1 := Nat.size_add_le_max (4 * pt.subId) c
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
          2 * (encList encIntBin tw).length + 6 * (encSum encNat encDomPoint (.inr pt)).length +
            30 := by
      have hb := encBool_length_le_two r'
      have hn : (encNat s').length = s'.size := by simp [Nat.size_eq_bits_len]
      have ha : (encIntBin a').length = a'.natAbs.size + 1 := length_encIntBin a'
      have hlen_p : (encDomPoint ⟨s', r', cs', a'⟩).length ≤
          2 * s'.size + 2 * (encList encIntBin cs').length + (a'.natAbs.size + 1) + 7 := by
        enc_len [encDomPoint_apply, encDomPointFields]
      omega
    have hwj_sz (k : ℕ) : (tw.getD k 0).natAbs.size + 1 ≤ (encList encIntBin tw).length + 1 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : tw[k]? with
      | none => simp
      | some w =>
        have hw := length_le_encList_of_mem encIntBin (List.mem_of_getElem? h)
        rw [length_encIntBin] at hw
        simp only [Option.getD_some]
        omega
    dsimp only [splitEmit]
    cases hc : pt.coords with
    | nil =>
      refine ⟨by simp, fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp
      rw [hp]
      exact hrec_bound _ _ _ _ (by simpa using h4s 0 (by decide)) (by simp) (by omega)
    | cons a rest =>
      have hcs_cons : (encList encIntBin (a :: rest)).length ≤ (encDomPoint pt).length :=
        hc ▸ hcs_pt
      have hrest_le : (encList encIntBin rest).length ≤ (encDomPoint pt).length := by
        rw [encList_cons, List.length_append] at hcs_cons
        omega
      split_ifs
      · simp
      all_goals
        refine ⟨by simp, fun p hp => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · first
          | exact hrec_bound _ _ _ _ (by simpa using h4s 0 (by decide)) hcs_cons (by omega)
          | exact hrec_bound _ _ _ _ (h4s 1 (by decide)) hcs_cons (by omega)
        · first
          | exact hrec_bound _ _ _ _ (h4s 2 (by decide)) hrest_le (by omega)
          | exact hrec_bound _ _ _ _ (h4s 3 (by decide)) hrest_le (by omega)
          | (have ha_add := Int.size_natAbs_add_le pt.acc (tw.getD rest.length 0)
             have hw := hwj_sz rest.length
             exact hrec_bound _ _ _ _ (h4s 2 (by decide)) hrest_le (by omega))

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
      encIn encSS (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    (((ComputableInO.fst (encList encIntBin) (encList encI)).prod
      (ComputableInO.constZero (encMid := encSplitState) (⟨0, 0⟩ : SplitState))).prod
      (ComputableInO.snd (encList encIntBin) (encList encI))).weaken
      ⟨4, fun _ => by dsimp only [encIn]; omega⟩ ⟨4, fun _ => by dsimp only [encIn]; omega⟩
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
        q.2 j)).length ≤ 1 * (lMaxS q + 1) := by
    have hfold : ∀ (xs : List (Sum ℕ DomPoint)) (tw : List ℤ) (st : SplitState),
        (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).1 = tw ∧
        (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).2.curLen.size ≤
          max st.curLen.size (listMax (fun x => (encI x).length) xs) ∧
        (xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)).2.pos ≤ st.pos + xs.length := by
      intro xs
      induction xs with
      | nil => intro tw st; exact ⟨rfl, le_max_left _ _, Nat.le_add_right _ _⟩
      | cons x xs ih =>
        intro tw st
        rw [List.foldl_cons, List.length_cons]
        cases x with
        | inl len =>
          dsimp only [splitNext]
          obtain ⟨h1a, h1b, h1c⟩ := ih tw ⟨len, 0⟩
          dsimp only at h1b h1c
          have hlen_sz : len.size ≤ (encI (.inl len)).length := by
            have hn : (encNat len).length = len.size := by simp [Nat.size_eq_bits_len]
            enc_len [encI]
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
    have htw_le : (encList encIntBin q.1.1).length ≤ (encS q.1).length := by enc_len [encS]
    have hcl_le : q.1.2.curLen.size ≤ (encS q.1).length := by
      have h0 := encSplitState_curLen_length_le q.1.2
      simp only [encNat_apply, Nat.size_eq_bits_len] at h0
      enc_len [encS]
    have hpos_le : q.1.2.pos.size ≤ (encS q.1).length := by
      have h0 := encSplitState_pos_length_le q.1.2
      simp only [encNat_apply, Nat.size_eq_bits_len] at h0
      enc_len [encS]
    set s := streamState q.1
      (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2)) q.2 j
    have hs_eq : s = (q.2.take j).foldl (fun p x => (p.1, splitNext p.2 x)) (q.1.1, q.1.2) := rfl
    have htk_len : (q.2.take j).length ≤ q.2.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    have hpos_sz : s.2.pos.size ≤ (encS q.1).length + Nat.size (q.2.length + 1) + 1 := by
      have hle : s.2.pos ≤ q.1.2.pos + q.2.length := (hs_eq ▸ h1c).trans (by omega)
      have ha := (Nat.size_le_size hle).trans (Nat.size_add_le_max q.1.2.pos q.2.length)
      have hq2 := Nat.size_le_size (by omega : q.2.length ≤ q.2.length + 1)
      omega
    have hcl_s : s.2.curLen.size ≤ max q.1.2.curLen.size
        (listMax (fun x => (encI x).length) (q.2.take j)) := hs_eq ▸ h1b
    have hs1 : s.1 = q.1.1 := hs_eq ▸ h1a
    have hn1 : (encNat s.2.curLen).length = s.2.curLen.size := by simp [Nat.size_eq_bits_len]
    have hn2 : (encNat s.2.pos).length = s.2.pos.size := by simp [Nat.size_eq_bits_len]
    have hs_len : (encS s).length ≤
        2 * (encList encIntBin q.1.1).length + 2 * s.2.curLen.size + s.2.pos.size + 2 := by
      enc_len [encS, encSplitState_apply, encSplitStateFields, hs1]
    dsimp only [lMaxS]
    omega
  have hout_le (q : (List ℤ × SplitState) × List (Sum ℕ DomPoint)) :
      (encList encDomPoint (goFn q)).length ≤ (q.2.length + 1) * (100 * lMaxS q + 200) := by
    have hgo_b : ∀ (xs : List (Sum ℕ DomPoint)) (st : SplitState),
        (∀ y ∈ xs, (encI y).length ≤ listMax (fun z => (encI z).length) q.2) →
        (runSplitStream.go q.1.1 st xs).length ≤ 2 * xs.length ∧
        ∀ p ∈ runSplitStream.go q.1.1 st xs, (encDomPoint p).length ≤ 6 * lMaxS q + 30 := by
      intro xs
      induction xs with
      | nil => intro st _; simp [runSplitStream.go]
      | cons x xs ih =>
        intro st hxs
        rw [runSplitStream.go, List.length_append, List.length_cons]
        obtain ⟨h1a, h1b⟩ := splitEmit_item_bound q.1.1 st x
        obtain ⟨h2a, h2b⟩ := ih (splitNext st x) fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        refine ⟨by omega, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · have hx_max := hxs x (List.mem_cons_self ..)
          have htw_le : (encList encIntBin q.1.1).length ≤ (encS q.1).length := by enc_len [encS]
          have hp_len := h1b p hp1
          dsimp only [lMaxS, encI] at hx_max ⊢
          omega
        · exact h2b p hp2
    obtain ⟨hba, hbb⟩ := hgo_b q.2 q.1.2 fun y hy => le_listMax (f := fun z => (encI z).length) hy
    exact (length_encList_le encDomPoint (goFn q) hbb).trans (by nlinarith)
  obtain ⟨df, hsf⟩ := ComputableInO.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_splitNextPair computableInPolyTime_splitEmitPair hgo_emit
    (lMax := lMaxS) (B := fun q => (q.2.length + 1) * (lMaxS q + 1)) 1 hstate_le
    (fun q j hj => by
      have h := le_listMax (f := fun x => (encI x).length) (List.getElem_mem hj)
      dsimp only [encI, lMaxS] at h ⊢
      omega)
    ⟨300, fun q => (hout_le q).trans (by nlinarith)⟩
  let W (q : List ℤ × List (Sum ℕ DomPoint)) :=
    (encList encIntBin q.1).length + listMax (fun x => (encI x).length) q.2 +
      Nat.size (q.2.length + 1)
  let D := max df 2
  have hD1 : 1 ≤ D := by omega
  have hbox_to_target (u : List ℤ × List (Sum ℕ DomPoint) → ℕ)
      (hu : u ≼ fun q => linearPolyBox 0 q.2.length (W q) D) :
      u ≼ fun q => (q.2.length + 1) * (W q + 1) ^ D := by
    simpa only [linearPolyBox, zero_add] using hu
  have hlmax_W : (fun q => lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1) ≼ W :=
    ⟨120, fun q => by
      have hst0 : (encSplitState ⟨0, 0⟩).length ≤ 6 := by decide
      dsimp only [lMaxS, encS, W]
      enc_len⟩
  have hlen_list : (fun q : List ℤ × List (Sum ℕ DomPoint) => (encList encI q.2).length) ≼
      fun q => linearPolyBox 0 q.2.length (W q) D :=
    BigOLe.encList_linearPolyBox encI (BigOLe.refl _)
      ⟨1, fun q x hx => by
        have := le_listMax (f := fun y => (encI y).length) hx
        dsimp only [W]
        omega⟩ hD1
  have hlen_tw : (fun q : List ℤ × List (Sum ℕ DomPoint) => (encList encIntBin q.1).length) ≼
      fun q => linearPolyBox 0 q.2.length (W q) D :=
    BigOLe.width_linearPolyBox ⟨1, fun q => by dsimp only [W]; omega⟩ hD1
  have hlen_in : (fun q => (encIn q).length) ≼ fun q => linearPolyBox 0 q.2.length (W q) D :=
    (BigOLe.of_le fun q => by dsimp only [encIn]; rw [length_encProd]).trans
      (((BigOLe.const_mul 2 hlen_tw).add (BigOLe.const 1 _)).add hlen_list)
  have hlen_ss : (fun q => (encStreamInput encS encI ((q.1, ⟨0, 0⟩), q.2)).length) ≼
      fun q => linearPolyBox 0 q.2.length (W q) D :=
    (BigOLe.of_le fun q => by
      have hst0 : (encSplitState ⟨0, 0⟩).length ≤ 6 := by decide
      change (encProd (encProd (encList encIntBin) encSplitState) (encList encI) _).length ≤ _
      rw [length_encProd, length_encProd]
      dsimp only
      exact Nat.add_le_add_right (by omega : _ ≤ 4 * (encList encIntBin q.1).length + 15) _).trans
      (((BigOLe.const_mul 4 hlen_tw).add (BigOLe.const 15 _)).add hlen_list)
  have hmul_df : (fun q => (q.2.length + 1) * (lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1) ^ df) ≼
      fun q => linearPolyBox 0 q.2.length (W q) D :=
    BigOLe.mul_pow_linearPolyBox ⟨1, fun _ => by dsimp only; omega⟩ hlmax_W (le_max_left _ _)
  have hpow_df : (fun q => (lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1) ^ df) ≼
      fun q => linearPolyBox 0 q.2.length (W q) D :=
    BigOLe.pow_linearPolyBox hlmax_W (le_max_left _ _)
  have hmul_B : (fun q => (q.2.length + 1) * (lMaxS ((q.1, ⟨0, 0⟩), q.2) + 1)) ≼
      fun q => linearPolyBox 0 q.2.length (W q) D :=
    BigOLe.mul_linearPolyBox ⟨1, fun _ => by dsimp only; omega⟩ hlmax_W hD1
  exact ⟨D, ((hsf.comp hprep).of_enc_eq fun _ => rfl).weaken
    (hbox_to_target _ (hlen_in.add (hlen_ss.add hmul_df)))
    (hbox_to_target _ (hlen_in.add (hpow_df.add hmul_B)))⟩

private lemma bSub_le_encDomPassParams (par : DomPassParams) :
    par.bSub ≤ (encDomPassParams par).length := by
  have h := encDomPassParams_bSub_length_le par
  simpa only [encUnary_apply, List.length_replicate] using h

private lemma bCoord_le_encDomPassParams (par : DomPassParams) :
    par.bCoord ≤ (encDomPassParams par).length := by
  have h := encDomPassParams_bCoord_length_le par
  simpa only [encUnary_apply, List.length_replicate] using h

private theorem weaken_passScaleBox {β : Type} {encOut : β ↪ List Bool}
    {f : DomPassParams × List DomPoint → β} {d : ℕ}
    (hf : ComputableInO f (encProd encDomPassParams (encList encDomPoint)) encOut
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d)) :
    ComputableInO f (encProd encDomPassParams (encList encDomPoint)) encOut
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ (max d 1))
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ (max d 1)) := by
  let D := max d 1
  have hbound : (fun q : DomPassParams × List DomPoint =>
      linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d) ≼
      fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ D := by
    refine ⟨2 ^ D + 6, fun q => ?_⟩
    set M := passScale q.1 q.2
    have hM1 : 1 ≤ M := by dsimp only [M, passScale]; omega
    have hlen : (encProd encDomPassParams (encList encDomPoint) q).length ≤
        6 * ((q.2.length + 1) * M) := by
      rw [length_encProd]
      have hl := length_encList_le encDomPoint q.2 fun p hp =>
        le_listMax (f := fun r => (encDomPoint r).length) hp
      dsimp only [M, passScale]
      nlinarith
    have hM_D : M ≤ M ^ D := Nat.le_self_pow (by dsimp only [D]; omega) M
    have hpow : (M + 1) ^ d ≤ 2 ^ D * M ^ D :=
      calc (M + 1) ^ d ≤ (2 * M) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * M ^ d := Nat.mul_pow _ _ _
        _ ≤ 2 ^ D * M ^ D := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide) (le_max_left d 1))
            (Nat.pow_le_pow_right hM1 (le_max_left d 1))
    dsimp only [linearPolyBox]
    have h1 := hlen.trans (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hM_D))
    have h2 : (q.2.length + 1) * (M + 1) ^ d ≤ 2 ^ D * ((q.2.length + 1) * M ^ D) :=
      (Nat.mul_le_mul_left _ hpow).trans_eq (by ring)
    have h12 := Nat.add_le_add h1 h2
    have h3 : 6 * ((q.2.length + 1) * M ^ D) + 2 ^ D * ((q.2.length + 1) * M ^ D) ≤
        (2 ^ D + 6) * ((q.2.length + 1) * M ^ D + 1) := by
      rw [← Nat.add_mul, Nat.add_comm 6]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact h12.trans h3
  exact hf.weaken hbound hbound

private theorem computableInO_streamMapWith_passBox {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {dS dL : ℕ} {sFn : DomPassParams × List DomPoint → σ}
    {LFn : DomPassParams × List DomPoint → List α} {f : σ × α → β}
    (hs : ComputableInO sFn (encProd encDomPassParams (encList encDomPoint)) encS
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) dS)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) dS))
    (hL : ComputableInO LFn (encProd encDomPassParams (encList encDomPoint)) (encList encA)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) dL)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) dL))
    (hf : ComputableInPolyTime f (encProd encS encA) encB)
    (hS_le : (fun q => (encS (sFn q)).length) ≼ fun q => passScale q.1 q.2)
    (hL_len : (fun q => (LFn q).length) ≼ fun q => q.2.length)
    (hL_mem : ∃ c, ∀ q, ∀ a ∈ LFn q, (encA a).length ≤ c * (passScale q.1 q.2 + 1)) :
    ∃ d, ComputableInO (fun q => (LFn q).map fun a => f (sFn q, a))
      (encProd encDomPassParams (encList encDomPoint)) (encList encB)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith f hf
  obtain ⟨c, hc⟩ := hL_mem
  let E (q : DomPassParams × List DomPoint) :=
    (encProd encDomPassParams (encList encDomPoint) q).length
  let N (q : DomPassParams × List DomPoint) := q.2.length
  let W (q : DomPassParams × List DomPoint) := passScale q.1 q.2
  let D := max (max (max dS dL) dm) 1
  have hD1 : 1 ≤ D := by omega
  have hpair := computableInO_prod_box hs hL
  have hW_arg : (fun q => (encS (sFn q)).length +
      listMax (fun a => (encA a).length) (LFn q) + 1) ≼ W :=
    (hS_le.add ⟨c, fun q => listMax_le (hc q)⟩).add (BigOLe.const 1 W)
  have hpair_len : (fun q => (encProd encS (encList encA) (sFn q, LFn q)).length) ≼
      fun q => linearPolyBox (E q) (N q) (W q) D :=
    (BigOLe.of_le fun q => by rw [length_encProd]).trans
      (((BigOLe.const_mul 2 (BigOLe.width_linearPolyBox hS_le hD1)).add
        (BigOLe.const 1 _)).add (BigOLe.encList_linearPolyBox encA hL_len ⟨c, hc⟩ hD1))
  have hstep : (fun q => linearPolyBox (E q) (N q) (W q) (max dS dL) +
      ((encProd encS (encList encA) (sFn q, LFn q)).length +
        ((LFn q).length + 1) * ((encS (sFn q)).length +
          listMax (fun a => (encA a).length) (LFn q) + 1) ^ dm)) ≼
      fun q => linearPolyBox (E q) (N q) (W q) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by dsimp only [D]; omega)).add
      (hpair_len.add (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N))
        hW_arg (by dsimp only [D]; omega)))
  exact ⟨D, (hm.comp hpair).weaken hstep hstep⟩

/-- Stages 1–2 of `bentleyPass`: sort `pts` by `(subId, headCoord, isRed)` via `radixSortLSB`. -/
private def bentleySorted (par : DomPassParams) (pts : List DomPoint) : List DomPoint :=
  (radixSortLSB (1 + par.bCoord + par.bSub) (pts.map fun p => (domSortKey par p, p))).map Prod.snd

private theorem computableInO_passParams_box :
    ComputableInO (fun q : DomPassParams × List DomPoint => q.1)
      (encProd encDomPassParams (encList encDomPoint)) encDomPassParams
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) 0)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) 0) :=
  (ComputableInO.fst encDomPassParams (encList encDomPoint)).weaken
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem computableInO_bentleySorted_box :
    ∃ d, ComputableInO (fun q : DomPassParams × List DomPoint => bentleySorted q.1 q.2)
      (encProd encDomPassParams (encList encDomPoint)) (encList encDomPoint)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d)
      (fun q => linearPolyBox (encProd encDomPassParams (encList encDomPoint) q).length
        q.2.length (passScale q.1 q.2) d) := by
  let encIn := encProd encDomPassParams (encList encDomPoint)
  let E (q : DomPassParams × List DomPoint) := (encIn q).length
  let N (q : DomPassParams × List DomPoint) := q.2.length
  let W (q : DomPassParams × List DomPoint) := passScale q.1 q.2
  have hpts_box : ComputableInO (fun q : DomPassParams × List DomPoint => q.2)
      encIn (encList encDomPoint)
      (fun q => linearPolyBox (E q) (N q) (W q) 0)
      (fun q => linearPolyBox (E q) (N q) (W q) 0) :=
    (ComputableInO.snd encDomPassParams (encList encDomPoint)).weaken
      BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  obtain ⟨dk, hkeyed⟩ := computableInO_streamMapWith_passBox computableInO_passParams_box hpts_box
    computableInPolyTime_domSortKeyItem
    ⟨1, fun q => by dsimp only [passScale]; omega⟩ (BigOLe.refl _)
    ⟨1, fun q p hp => by
      have := le_listMax (f := fun r => (encDomPoint r).length) hp
      dsimp only [passScale]
      omega⟩
  have hb1_pt : ComputableInPolyTime (fun par : DomPassParams => 1 + par.bCoord + par.bSub)
      encDomPassParams encNat := by polytime
  obtain ⟨db1, _, hdb1⟩ := hb1_pt.exists_degree
  have hb1_box := computableInO_comp_polyBox computableInO_passParams_box hdb1.inO
    ⟨1, fun q => by dsimp only [W, passScale]; omega⟩
  have hkey_mem : ∀ q : DomPassParams × List DomPoint,
      ∀ r ∈ q.2.map fun p => (domSortKey q.1 p, p),
        (encProd encBits encDomPoint r).length ≤ 8 * (W q + 1) := by
    intro q r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hp_le := le_listMax (f := fun r => (encDomPoint r).length) hp
    have h1 := bSub_le_encDomPassParams q.1
    have h2 := bCoord_le_encDomPassParams q.1
    enc_len [domSortKey, length_lowBits, W, passScale]
  obtain ⟨dr, _, hrad⟩ := computableInO_radixSortLSB_box hb1_box hkeyed (BigOLe.refl _)
    ⟨3, fun q => by
      have := bSub_le_encDomPassParams q.1
      have := bCoord_le_encDomPassParams q.1
      dsimp only [W, passScale]
      omega⟩
    (BigOLe.of_le fun q => by simp) ⟨8, hkey_mem⟩
  obtain ⟨ds, hsnd⟩ := computableInO_streamMap_box hrad
    (ComputableInPolyTime.snd encBits encDomPoint)
    (BigOLe.of_le fun q => by rw [(perm_radixSortLSB _ _).length_eq, List.length_map])
    ⟨8, fun q r hr => hkey_mem q r ((perm_radixSortLSB _ _).subset hr)⟩
  exact ⟨ds, hsnd.of_enc_eq fun _ => rfl⟩

/-- Native `MultiTapeTM` complexity of one complete `bentleyPass`. -/
theorem computableInO_bentleyPass :
    ∃ d, ComputableInO (fun q : DomPassParams × List DomPoint => bentleyPass q.1 q.2)
      (encProd encDomPassParams (encList encDomPoint)) (encList encDomPoint)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d) := by
  let encIn := encProd encDomPassParams (encList encDomPoint)
  let encSI := encSum encNat encDomPoint
  let E (q : DomPassParams × List DomPoint) := (encIn q).length
  let N (q : DomPassParams × List DomPoint) := q.2.length
  let W (q : DomPassParams × List DomPoint) := passScale q.1 q.2
  have hparField_box {β : Type} {encB : β ↪ List Bool} {f : DomPassParams → β}
      (hf : ComputableInO f encDomPassParams encB
        (fun p => (encDomPassParams p).length) (fun p => (encDomPassParams p).length)) :
      ComputableInO (fun q : DomPassParams × List DomPoint => f q.1) encIn encB
        (fun q => linearPolyBox (E q) (N q) (W q) 0)
        (fun q => linearPolyBox (E q) (N q) (W q) 0) := by
    have hb : (fun q : DomPassParams × List DomPoint =>
        (encIn q).length + (encDomPassParams q.1).length) ≼
        fun q => linearPolyBox (E q) (N q) (W q) 0 :=
      ⟨2, fun q => by
        dsimp only [linearPolyBox, E, encIn]
        rw [length_encProd]
        omega⟩
    exact (hf.comp (ComputableInO.fst encDomPassParams (encList encDomPoint))).weaken hb hb
  have hbSub_box := hparField_box encDomPassParams_bSub_inO
  have htw_box := hparField_box encDomPassParams_topWeights_inO
  obtain ⟨ds, hsorted_box⟩ := computableInO_bentleySorted_box
  have hsorted_perm (q : DomPassParams × List DomPoint) : (bentleySorted q.1 q.2).Perm q.2 := by
    have h := (perm_radixSortLSB (1 + q.1.bCoord + q.1.bSub)
      (q.2.map fun p => (domSortKey q.1 p, p))).map Prod.snd
    simpa only [bentleySorted, List.map_map, Function.comp_def, List.map_id'] using h
  have hsorted_max (q : DomPassParams × List DomPoint) :
      listMax (fun p => (encDomPoint p).length) (bentleySorted q.1 q.2) ≤
        listMax (fun p => (encDomPoint p).length) q.2 :=
    listMax_le fun p hp =>
      le_listMax (f := fun r => (encDomPoint r).length) ((hsorted_perm q).subset hp)
  obtain ⟨drl, hrl⟩ := computableInO_computeRunLengths
  have hrls_box : ComputableInO
      (fun q : DomPassParams × List DomPoint => computeRunLengths (bentleySorted q.1 q.2))
      encIn (encList (encProd encNat encNat))
      (fun q => linearPolyBox (E q) (N q) (W q) (max ds drl))
      (fun q => linearPolyBox (E q) (N q) (W q) (max ds drl)) := by
    have hstep : (fun q : DomPassParams × List DomPoint =>
        linearPolyBox (E q) (N q) (W q) ds +
          ((bentleySorted q.1 q.2).length + 1) *
            (listMax (fun p => (encDomPoint p).length) (bentleySorted q.1 q.2) +
              Nat.size ((bentleySorted q.1 q.2).length + 1) + 1) ^ drl) ≼
        fun q => linearPolyBox (E q) (N q) (W q) (max ds drl) :=
      (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)).add
        (BigOLe.mul_pow_linearPolyBox
          ⟨1, fun q => by
            dsimp only [N]
            rw [(hsorted_perm q).length_eq]
            omega⟩
          ⟨1, fun q => by
            have := hsorted_max q
            dsimp only [W, passScale]
            rw [(hsorted_perm q).length_eq]
            omega⟩ (le_max_right _ _))
    exact (hrl.comp hsorted_box).weaken hstep hstep
  have hrls_len : (fun q : DomPassParams × List DomPoint =>
      (computeRunLengths (bentleySorted q.1 q.2)).length) ≼ N :=
    ⟨1, fun q => by
      have h := (computeRunLengths_bounds (bentleySorted q.1 q.2)).1
      rw [(hsorted_perm q).length_eq] at h
      dsimp only [N]
      omega⟩
  have hrls_mem : ∀ q : DomPassParams × List DomPoint,
      ∀ r ∈ computeRunLengths (bentleySorted q.1 q.2),
        (encProd encNat encNat r).length ≤ 4 * (W q + 1) := by
    intro q r hr
    have hr' := (computeRunLengths_bounds (bentleySorted q.1 q.2)).2 r hr
    rw [(hsorted_perm q).length_eq] at hr'
    have h1 := ((Nat.size_le_size hr'.1).trans
      (listMax_subId_size_le (bentleySorted q.1 q.2))).trans (hsorted_max q)
    have h2 := Nat.size_le_size hr'.2
    have hn1 : (encNat r.1).length = r.1.size := by simp [Nat.size_eq_bits_len]
    have hn2 : (encNat r.2).length = r.2.size := by simp [Nat.size_eq_bits_len]
    enc_len [W, passScale]
  have hbSub_W : (fun q : DomPassParams × List DomPoint => (encUnary q.1.bSub).length) ≼ W :=
    ⟨1, fun q => by have := bSub_le_encDomPassParams q.1; enc_len [W, passScale]⟩
  obtain ⟨dhdr, hhdr_box⟩ := computableInO_streamMapWith_passBox hbSub_box hrls_box
    computableInPolyTime_hdrItem hbSub_W hrls_len ⟨4, hrls_mem⟩
  obtain ⟨dpt, hpt_box⟩ := computableInO_streamMapWith_passBox hbSub_box hsorted_box
    computableInPolyTime_ptItem hbSub_W (BigOLe.of_le fun q => (hsorted_perm q).length_eq.le)
    ⟨1, fun q p hp => by
      have := (le_listMax (f := fun r => (encDomPoint r).length) hp).trans (hsorted_max q)
      dsimp only [passScale]
      omega⟩
  let items (q : DomPassParams × List DomPoint) : List (List Bool × Sum ℕ DomPoint) :=
    ((computeRunLengths (bentleySorted q.1 q.2)).map fun r : ℕ × ℕ =>
        (false :: BitString.lowBits q.1.bSub r.1, Sum.inl r.2)) ++
      ((bentleySorted q.1 q.2).map fun p : DomPoint =>
        (true :: BitString.lowBits q.1.bSub p.subId, Sum.inr p))
  have hitems_box := computableInO_append_box hhdr_box hpt_box
  obtain ⟨db2, _, hdb2⟩ := computableInPolyTime_oneAddBSub.exists_degree
  have hb2_box := computableInO_comp_polyBox computableInO_passParams_box hdb2.inO
    ⟨1, fun q => by dsimp only [W, passScale]; omega⟩
  have hitem_mem : ∀ q x, x ∈ items q → (encProd encBits encSI x).length ≤ 10 * (W q + 1) := by
    intro q x hx
    have hb := bSub_le_encDomPassParams q.1
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      have hr' := (computeRunLengths_bounds (bentleySorted q.1 q.2)).2 r hr
      rw [(hsorted_perm q).length_eq] at hr'
      have hr2 := Nat.size_le_size hr'.2
      have hn : (encNat r.2).length = r.2.size := by simp [Nat.size_eq_bits_len]
      enc_len [encSI, length_lowBits, W, passScale]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      have hp_le := (le_listMax (f := fun r => (encDomPoint r).length) hp).trans (hsorted_max q)
      enc_len [encSI, length_lowBits, W, passScale]
  have hitems_len_le (q : DomPassParams × List DomPoint) :
      (items q).length ≤ 2 * (q.2.length + 1) := by
    have h := (computeRunLengths_bounds (bentleySorted q.1 q.2)).1
    rw [(hsorted_perm q).length_eq] at h
    dsimp only [items]
    rw [List.length_append, List.length_map, List.length_map, (hsorted_perm q).length_eq]
    omega
  obtain ⟨dr2, _, hrad2_box⟩ := computableInO_radixSortLSB_box hb2_box hitems_box (BigOLe.refl _)
    ⟨2, fun q => by have := bSub_le_encDomPassParams q.1; dsimp only [W, passScale]; omega⟩
    ⟨2, hitems_len_le⟩ ⟨10, hitem_mem⟩
  obtain ⟨dm2, hmerged_box⟩ := computableInO_streamMap_box hrad2_box
    (ComputableInPolyTime.snd encBits encSI)
    (BigOLe.of_le (fun q => (perm_radixSortLSB _ _).length_eq.le) |>.trans ⟨2, hitems_len_le⟩)
    ⟨10, fun q x hx => hitem_mem q x ((perm_radixSortLSB _ _).subset hx)⟩
  obtain ⟨dsp, hsp⟩ := computableInO_runSplitStream
  let merged (q : DomPassParams × List DomPoint) : List (Sum ℕ DomPoint) :=
    (radixSortLSB (1 + q.1.bSub) (items q)).map Prod.snd
  let D := max (max 0 dm2) dsp
  have hfinal_box : ComputableInO
      (fun q : DomPassParams × List DomPoint => bentleyPass q.1 q.2) encIn (encList encDomPoint)
      (fun q => linearPolyBox (E q) (N q) (W q) D)
      (fun q => linearPolyBox (E q) (N q) (W q) D) := by
    have hstep : (fun q : DomPassParams × List DomPoint =>
        linearPolyBox (E q) (N q) (W q) (max 0 dm2) +
          ((merged q).length + 1) * ((encList encIntBin q.1.topWeights).length +
            listMax (fun x => (encSI x).length) (merged q) +
            Nat.size ((merged q).length + 1) + 1) ^ dsp) ≼
        fun q => linearPolyBox (E q) (N q) (W q) D := by
      refine (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl
        (le_max_left _ _)).add ?_
      refine BigOLe.mul_pow_linearPolyBox
        ⟨3, fun q => by
          have := hitems_len_le q
          dsimp only [merged, N]
          rw [List.length_map, (perm_radixSortLSB _ _).length_eq]
          omega⟩
        ⟨20, fun q => ?_⟩ (le_max_right _ _)
      have htw := encDomPassParams_topWeights_length_le q.1
      have hmlen : (merged q).length ≤ 2 * (q.2.length + 1) := by
        dsimp only [merged]
        rw [List.length_map, (perm_radixSortLSB _ _).length_eq]
        exact hitems_len_le q
      have hsz : Nat.size ((merged q).length + 1) ≤ Nat.size (q.2.length + 1) + 3 := by
        have h1 := (Nat.size_le_size
            (by omega : (merged q).length + 1 ≤ 4 * (q.2.length + 1))).trans
          (Nat.size_mul_le 4 (q.2.length + 1))
        have h4 : (4 : ℕ).size = 3 := by decide
        omega
      have hmmax : listMax (fun x => (encSI x).length) (merged q) ≤ 10 * (W q + 1) := by
        refine listMax_le fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have h1 := hitem_mem q y ((perm_radixSortLSB _ _).subset hy)
        enc_len at h1
      dsimp only [W, passScale] at htw hsz hmmax ⊢
      omega
    exact ((hsp.comp (computableInO_prod_box htw_box hmerged_box)).of_enc_eq fun _ => rfl).weaken
      hstep hstep
  exact ⟨max D 1, weaken_passScaleBox hfinal_box⟩

/-- Helper stream for `countLeafSorted` emitting `[total]` on `none`. -/
private def leafTallyStreamGo (st : LeafTallyState) : List (Option DomPoint) → List ℕ
  | [] => []
  | some p :: xs => leafTallyStreamGo (leafTallyStep st p) xs
  | none :: xs => st.total :: leafTallyStreamGo st xs

private lemma leafTally_total_size_le {st : LeafTallyState} {len v : ℕ}
    (hv : v ≤ st.total + len * (st.seenRed + len)) :
    v.size ≤ 2 * (encLeafTallyState st).length + 3 * Nat.size (len + 1) + 4 := by
  have hsr := encLeafTallyState_seenRed_length_le st
  have htot := encLeafTallyState_total_length_le st
  simp only [encNat_apply, Nat.size_eq_bits_len] at hsr htot
  have ha1 := (Nat.size_le_size hv).trans (Nat.size_add_le_max _ _)
  have hm1 := Nat.size_mul_le len (st.seenRed + len)
  have ha2 := Nat.size_add_le_max st.seenRed len
  have hlen := Nat.size_le_size (by omega : len ≤ len + 1)
  omega

/-- Native `MultiTapeTM` complexity of `countLeafSorted` via `ComputableInO.streamFold`. -/
theorem computableInO_countLeafSorted :
    ∃ d, ComputableInO countLeafSorted (encList encDomPoint) encNat
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d) := by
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
      intro xs
      induction xs with
      | nil => intro st; rfl
      | cons p xs ih =>
        intro st
        simp only [List.map_cons, List.cons_append, leafTallyStreamGo, List.foldl_cons, ih]
    exact hgo pts ⟨false, 0, 0, 0⟩
  let lMaxL (q : LeafTallyState × List (Option DomPoint)) : ℕ :=
    20 * ((encLeafTallyState q.1).length +
      listMax (fun o => (encOption encDomPoint o).length) q.2 +
      Nat.size (q.2.length + 1) + 1)
  have hfold_go : ∀ (xs : List (Option DomPoint)) (st : LeafTallyState),
      let f := xs.foldl (fun s x => nextOpt (s, x)) st
      f.curId.size ≤ max st.curId.size (listMax (fun o => (encOption encDomPoint o).length) xs) ∧
      f.seenRed ≤ st.seenRed + xs.length ∧
      f.total ≤ st.total + xs.length * (st.seenRed + xs.length) ∧
      (leafTallyStreamGo st xs).length ≤ xs.length ∧
      ∀ v ∈ leafTallyStreamGo st xs, v ≤ st.total + xs.length * (st.seenRed + xs.length) := by
    intro xs
    induction xs with
    | nil => intro st; simp [leafTallyStreamGo]
    | cons x xs ih =>
      intro st
      rw [List.foldl_cons, List.length_cons]
      cases x with
      | none =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih st
        refine ⟨h1.trans ?_, h2.trans (by omega), h3.trans (by nlinarith), ?_, fun v hv => ?_⟩
        · simp only [listMax, List.map_cons, List.foldr_cons]
          exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
        · simp only [leafTallyStreamGo, List.length_cons]
          omega
        · rw [leafTallyStreamGo] at hv
          rcases List.mem_cons.mp hv with rfl | hv2
          · exact Nat.le_add_right _ _
          · exact (h5 v hv2).trans (by nlinarith)
      | some p =>
        have hp_sz : p.subId.size ≤ (encOption encDomPoint (some p)).length := by
          rw [encOption_some, List.length_cons]
          exact (subId_size_le_encDomPoint p).trans (Nat.le_succ _)
        have hstep : nextOpt (st, some p) = leafTallyStep st p := rfl
        rw [leafTallyStreamGo, hstep]
        dsimp only [leafTallyStep]
        set seen := if st.hasCur && (p.subId == st.curId) then st.seenRed else 0
        have hseen : seen ≤ st.seenRed := by
          dsimp only [seen]
          split_ifs <;> omega
        cases p.isRed
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih ⟨true, p.subId, seen, st.total + seen⟩
          dsimp only at h1 h2 h3 h4 h5
          refine ⟨h1.trans ?_, by omega, h3.trans (by nlinarith), by omega,
            fun v hv => (h5 v hv).trans (by nlinarith)⟩
          simp only [listMax, List.map_cons, List.foldr_cons]
          exact max_le (hp_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
            ((le_max_right _ _).trans (le_max_right _ _))
        · simp only [↓reduceIte]
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih ⟨true, p.subId, seen + 1, st.total⟩
          dsimp only at h1 h2 h3 h4 h5
          refine ⟨h1.trans ?_, by omega, h3.trans (by nlinarith), by omega,
            fun v hv => (h5 v hv).trans (by nlinarith)⟩
          simp only [listMax, List.map_cons, List.foldr_cons]
          exact max_le (hp_sz.trans ((le_max_left _ _).trans (le_max_right _ _)))
            ((le_max_right _ _).trans (le_max_right _ _))
  have hstate_le (q : LeafTallyState × List (Option DomPoint)) (j : ℕ) (_ : j ≤ q.2.length) :
      (encLeafTallyState (streamState q.1 nextOpt q.2 j)).length ≤ 1 * (lMaxL q + 1) := by
    obtain ⟨h1a, h1b, h1c, _, _⟩ := hfold_go (q.2.take j) q.1
    set s := streamState q.1 nextOpt q.2 j
    have hs_eq : s = (q.2.take j).foldl (fun st x => nextOpt (st, x)) q.1 := rfl
    have htk_max : listMax (fun o => (encOption encDomPoint o).length) (q.2.take j) ≤
        listMax (fun o => (encOption encDomPoint o).length) q.2 :=
      listMax_le fun o ho => le_listMax (f := fun o => (encOption encDomPoint o).length)
        (List.mem_of_mem_take ho)
    have htk_len : (q.2.take j).length ≤ q.2.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    have hst_id := encLeafTallyState_curId_length_le q.1
    have hst_sr := encLeafTallyState_seenRed_length_le q.1
    simp only [encNat_apply, Nat.size_eq_bits_len] at hst_id hst_sr
    have hq2_sz := Nat.size_le_size (by omega : q.2.length ≤ q.2.length + 1)
    have hsr_sz :
        s.seenRed.size ≤ (encLeafTallyState q.1).length + Nat.size (q.2.length + 1) + 1 := by
      have ha := (Nat.size_le_size ((hs_eq ▸ h1b).trans (by omega))).trans
        (Nat.size_add_le_max q.1.seenRed q.2.length)
      omega
    have htot_sz := leafTally_total_size_le
      ((hs_eq ▸ h1c).trans (Nat.add_le_add_left (Nat.mul_le_mul htk_len (by omega)) _))
    have hid : s.curId.size ≤ max q.1.curId.size
        (listMax (fun o => (encOption encDomPoint o).length) (q.2.take j)) := hs_eq ▸ h1a
    have hb := encBool_length_le_two s.hasCur
    have hn1 : (encNat s.curId).length = s.curId.size := by simp [Nat.size_eq_bits_len]
    have hn2 : (encNat s.seenRed).length = s.seenRed.size := by simp [Nat.size_eq_bits_len]
    have hn3 : (encNat s.total).length = s.total.size := by simp [Nat.size_eq_bits_len]
    have hs_len : (encLeafTallyState s).length ≤
        2 * s.curId.size + 2 * s.seenRed.size + s.total.size + 7 := by
      enc_len [encLeafTallyState_apply, encLeafTallyStateFields]
    dsimp only [lMaxL]
    omega
  have hout_le (q : LeafTallyState × List (Option DomPoint)) :
      (encList encNat (leafTallyStreamGo q.1 q.2)).length ≤
        (q.2.length + 1) * (4 * lMaxL q + 4) := by
    obtain ⟨_, _, _, hba, hbb⟩ := hfold_go q.2 q.1
    have hitem : ∀ v ∈ leafTallyStreamGo q.1 q.2, (encNat v).length ≤ lMaxL q := fun v hv => by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      have h := leafTally_total_size_le (hbb v hv)
      dsimp only [lMaxL]
      omega
    exact (length_encList_le encNat (leafTallyStreamGo q.1 q.2) hitem).trans
      (Nat.mul_le_mul (hba.trans (Nat.le_succ _)) (by omega))
  obtain ⟨df, hsf⟩ := ComputableInO.streamFold Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_leafTallyNextOpt computableInPolyTime_leafTallyEmitOpt hrec_emit
    (lMax := lMaxL) (B := fun q => (q.2.length + 1) * (lMaxL q + 1)) 1 hstate_le
    (fun q j hj => by
      have h := le_listMax (f := fun o => (encOption encDomPoint o).length) (List.getElem_mem hj)
      dsimp only [lMaxL]
      omega)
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
    (⟨false, 0, 0, 0⟩ : LeafTallyState) (C := 300) hsf hlmax_bound
  have hhead := (ComputableInO.headD' (enc := encNat) (0 : ℕ)).comp hgo
  have heq_cnt : (fun pts : List DomPoint =>
      (leafTallyStreamGo ⟨false, 0, 0, 0⟩ (pts.map some ++ [none])).headD 0) = countLeafSorted := by
    funext pts
    rw [hrec_eq pts]
    rfl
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
          (4 * lMaxL (⟨false, 0, 0, 0⟩, pts.map some ++ [none]) + 4) ≤ 2500 * U :=
        calc _ ≤ (2 * (pts.length + 1)) * (1200 * M ^ D) :=
              Nat.mul_le_mul (by omega) (by have := hlmax_bound pts; omega)
          _ = 2400 * U := by dsimp only [U]; ring
          _ ≤ 2500 * U := by omega
      exact h1.trans h2
    dsimp only [Function.comp_apply, M, U] at hlen_out ⊢
    omega

end MultiTapeComplexity

/-! ### Non-Vacuity & Boundary Witnesses -/

section Witnesses

-- Positive 2D instance with negative coordinates, coordinate ties, and a negative weight:
-- verifies `BentleyInv`, exact `domPairCount` preservation through `R = 4` passes, and leaf
-- termination (`coords = []`).
private example :
    let par : DomPassParams :=
      { topWeights := [-2, 5], bSub := 6, bCoord := 4, coordShift := 4 }
    let pts : List DomPoint :=
      [ ⟨0, true,  [1, -2], 0⟩,
        ⟨0, true,  [-1, 2], 2⟩,
        ⟨0, false, [-1, -2], 3⟩,
        ⟨0, false, [1, 0], 1⟩ ]
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    BentleyInv par 4 20 2 0 pts ∧
    domPairCount par.topWeights P ((bentleyPass par)^[4] pts) = 3 ∧
    (∀ p ∈ (bentleyPass par)^[4] pts, p.coords = []) := by
  intro par pts P
  have hinv : BentleyInv par 4 20 2 0 pts := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have h := bentleyPass_iterate_spec par P 4 20 2 (by decide) (by decide) pts hinv 4 le_rfl
  refine ⟨hinv, by rw [h.1]; decide, fun p hp => ?_⟩
  have hsub := h.2.1.hsub p hp
  have hbud := h.2.1.hbud p.subId hsub p (List.mem_filter.mpr ⟨hp, beq_self_eq_true _⟩)
  rcases hbud with h0 | hle
  · exact List.eq_nil_of_length_eq_zero h0
  · exact List.eq_nil_of_length_eq_zero (by omega)

-- Boundary witness at `R = 1`, `bSub = 0` (`4 ^ (1 - 1) = 1 ≤ 2 ^ 0`): verifies exactness when
-- `bSub = 0` is tight and `coordShift = 0` is nonnegative.
private example :
    let par : DomPassParams := { topWeights := [4], bSub := 0, bCoord := 3, coordShift := 0 }
    let pts : List DomPoint := [⟨0, true, [], 5⟩, ⟨0, false, [], 4⟩]
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    domPairCount par.topWeights P ((bentleyPass par)^[1] pts) = 1 := by
  intro par pts P
  have h := bentleyPass_iterate_spec par P 1 10 0 (by decide) (by decide) pts
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide) 1 le_rfl
  rw [h.1]
  decide

-- Negative witness: mixed `coords.length` within the same `subId` violates `BentleyInv`.
private example :
    let par : DomPassParams := { topWeights := [3, 5], bSub := 6, bCoord := 4, coordShift := 4 }
    ¬ BentleyInv par 4 20 2 0 [⟨0, true, [2], 0⟩, ⟨0, false, [1, 1], 0⟩] := by
  intro par h
  have := h.hunif ⟨0, true, [2], 0⟩ (by simp) ⟨0, false, [1, 1], 0⟩ (by simp) rfl
  simp at this

-- Leaf tally witness across two groups exercising `countLeafSorted_flatMap_range_eq_domPairCount`.
private example :
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    let grp : ℕ → List DomPoint := fun id =>
      if id == 0 then [⟨0, true, [], 5⟩, ⟨0, false, [], 4⟩, ⟨0, true, [], 1⟩]
      else if id == 1 then [⟨1, true, [], 6⟩, ⟨1, false, [], 6⟩]
      else []
    countLeafSorted ((List.range 2).flatMap grp) =
      domPairCount [3, 5] P ((List.range 2).flatMap grp) ∧
    countLeafSorted ((List.range 2).flatMap grp) = 2 := by
  intro P grp
  have h := countLeafSorted_flatMap_range_eq_domPairCount [3, 5] P 2 grp
    (by decide) (by decide) (by
      intro id hid i j hi hj hri hbj
      rcases (by omega : id = 0 ∨ id = 1) with rfl | rfl
      · have h3 : i < 3 ∧ j < 3 := by
          simp [grp] at hi hj
          omega
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          simp [grp, P] at hri hbj ⊢
      · have h2 : i < 2 ∧ j < 2 := by
          simp [grp] at hi hj
          omega
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          simp [grp, P] at hri hbj ⊢)
  exact ⟨h, by rw [h]; decide⟩

end Witnesses

end Cslib.Algorithms.BentleyDominance
