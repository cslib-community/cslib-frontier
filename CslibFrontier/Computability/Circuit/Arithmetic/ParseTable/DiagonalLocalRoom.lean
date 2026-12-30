/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalJobRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerVerdict
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectedCopyCounts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactHeadGrowth
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The local-room schedule of the diagonal verifier

The diagonal verifier runs its local jobs at a local clock `m = ⌊n ^ ε⌋₊`, for
`ε = 1 / (d_loc + 1)`, at the depth `⌈log₂ m / divisor⌉₊` of a fixed divisor, and with the input
width `W` of a port of the private bucket. Three theorems take the room of these jobs as premises:
`NativeLocalJob.freeDiagramCoefficient_eq_localGuardFlatSum` asks that the compile ceiling, the
witness cap `padded` and `2 ^ low` are at most `root ^ 10` and that every recipe has at most
`padded` hidden bits, `NativeLocalJob.diagonal_segment_bounds` asks that the job length is at most
`n.sqrt`, and `NativeLocalJob.exists_localProcessor` asks that
`c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20`. This file chooses the divisor and the
scales once, before the border exponents, so that all of them hold together with the bounds that
the static tables of the verifier need.

The witness cap is `NativeLocalJob.localPadded`: the operation count of the compact head times
`1024 * (compileCeiling T depth W W + 1)`. The tenth root `q` of the compile ceiling satisfies
`(q + 1) ^ 10 ≤ 1024 * (compileCeiling T depth W W + 1)`, so every recipe has at most
`localPadded T depth W` hidden bits (`NativeLocalJob.hidden_le_localPadded`).

Every structural count of the tables at depth `depth` (the union halo, the compact head, the
compile ceiling, the witness cap, the claim copies, the field growth, the divisor power, the
layouts and the output bases) is at most a constant `C` of the tables times a small power of
`A = b ^ depth`, for one base `b` of the tables, and a factor of `W`. The depth is chosen so that
`A ^ 40` fits in one bucket of `2 ^ (m.log2 / 20)` rows, so `A ≤ m ^ (1 / 800)`, and a port has
`W + 1 ≤ m ^ (1 / 8)`. Then the job length plus one is at most `m ^ (1 / 4)`, which is at most
`n.sqrt`, and `c_loc * (m ^ (1 / 4)) ^ d_loc ≤ n ^ 20` once `m` covers `c_loc`.

## Main definitions

* `NativeLocalJob.localPadded`: the witness cap of the local jobs.
* `NativeLocalJob.DiagonalJobRoom`: the room of the local jobs at one depth, width and clock.
* `NativeLocalJob.DiagonalRecordBounds`: the bounds on the base records, the halos and the copies
  that the static tables use.

## Main results

* `NativeLocalJob.hidden_le_localPadded`: every recipe of a summand has at most
  `localPadded T depth W` hidden bits.
* `NativeLocalJob.exists_localRoom_schedule`: the choice of the constant, the depth divisor and the
  scales, with room for the local jobs, the records and the private bucket.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Real RecordWords.NativeLinked
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

/-! ### The witness cap -/

/-- **The witness cap of the local jobs** at depth `depth` and input width `W`: the operation
count `iterOpsCountBound T.degrees depth` of a compact head times
`1024 * (compileCeiling T depth W W + 1)`. -/
@[expose] def localPadded {K D : Type} [Fintype D] (T : BlockTables K D) (depth W : ℕ) : ℕ :=
  iterOpsCountBound T.degrees depth * (1024 * (compileCeiling T depth W W + 1))

/-- The compile ceiling is at most the witness cap, since a compact head has at least one
operation. -/
theorem compileCeiling_le_localPadded {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth W : ℕ) : compileCeiling T depth W W ≤ localPadded T depth W := by
  have h1 : 1 ≤ iterOpsCountBound T.degrees depth := by
    cases depth <;> simp only [iterOpsCountBound] <;> omega
  unfold localPadded
  nlinarith

section Hidden

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  {scalar : Fin card → K} {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The hidden width of a recipe is at most the witness cap.** Let `hd` be the decision tree of
an iteration whose summands follow the fixed grid (`fixed`), with input widths at most `W`,
invariant under translation by the input lane of a terminal position `x` (`hN`), and whose guess
tapes fit the public widths from `W` (`fits`), and let `scalar` be injective. Then the recipe of
the local data of a summand `j` at `x`, in any bank `bank`, has at most `localPadded T depth W`
hidden bits. -/
theorem hidden_le_localPadded (hinj : Function.Injective scalar) {W : ℕ}
    (fits : ∀ i, TapeFits T e T.fieldGrowth r depth k W (dec.write i))
    (hd : T.IterationDecision v r depth L N I F M paths dec)
    (x : NumberedPosition (T.outputBases depth k) r)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r depth x.2) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W) (j : I)
    (bank : ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).prepared
      (RecordFamily.original _)).ScalarBank x scalar) :
    ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).extract
      (laneOrders canonicalOrders) x bank).recipe.hidden ≤ localPadded T depth W := by
  let c := compileCeiling T depth W W
  obtain ⟨q, hq, hc_lt⟩ : ∃ q, q ^ 10 ≤ c ∧ c < (q + 1) ^ 10 :=
    ⟨_, Nat.pow_nthRoot_le (.inl (by decide)), Nat.lt_pow_nthRoot_add_one (by decide) c⟩
  have hroot : (q + 1) ^ 10 ≤ 1024 * (c + 1) := by
    have := add_pow_le (Nat.zero_le q) (Nat.zero_le 1) 10
    norm_num at this
    omega
  exact (hidden_extract_le e scalar fixed hinj fits hd x hN hW hc_lt.le j bank).trans
    (Nat.mul_le_mul_left _ hroot)

end Hidden

/-! ### The room of the jobs and the records -/

/-- **The room of the local jobs** at depth `depth`, input width `W` and local clock `m`: the
witness cap `localPadded T depth W` is at most `clockRoot m ^ 10`, and the job length `J` at the
base bound `diagonalBaseLength`, the lane bits `m.log2 / 20`, claim words of `m.log2` bits and
directory words of `q = ⌈log₂ (T.fieldGrowth ^ depth * (W + 1) + 1)⌉` bits satisfies
`J ≤ n.sqrt` and `c_loc * (J + 1) ^ d_loc ≤ n ^ 20`. These are premises of
`freeDiagramCoefficient_eq_localGuardFlatSum`, `diagonal_segment_bounds` and
`exists_localProcessor`, at the choices of the schedule. -/
structure DiagonalJobRoom {K D : Type} [Fintype D] (T : BlockTables K D)
    (card depth W rV wc m hdrBound c_loc d_loc n : ℕ) : Prop where
  /-- The witness cap is at most `clockRoot m ^ 10`. -/
  padded : localPadded T depth W ≤ clockRoot m ^ 10
  /-- The job length `J` is at most `n.sqrt`, and `c_loc * (J + 1) ^ d_loc ≤ n ^ 20`. -/
  budget :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    let J := diagonalJobLength T depth W (diagonalBaseLength T depth W W.size (clockRoot m) m
      (localPadded T depth W) q wc hdrBound) rV wc (m.log2 / 20) card m.log2 q
    J ≤ n.sqrt ∧ c_loc * (J + 1) ^ d_loc ≤ n ^ 20

/-- **The bounds on the records** at depth `depth`, input width `W`, local clock `m` and `h` lane
bits, with a constant `C`: the propagated width `(T.fieldGrowth + 1) ^ depth * (W + 1)` is at most
`m`, the copy bound is below `2 ^ m.log2`, the halo and the base are at most `3 * C` and
`600 * C + 1800` times `m ^ (13 / 400)`, and the layouts times the output bases times the base and
the halo are at most `(wc + 1) * n`. In the schedule, `C` is the largest growth coefficient of
the tables, the structural counts are at most `C` times powers of `A = b ^ depth` with
`A ≤ m ^ (1 / 800)`, and `13 / 400 = 16 / 800 + 1 / 80` allows sixteen factors of `A` and five of
`log₂ m + 1 ≤ m ^ (1 / 400)`; `3 * C` is the halo bound of `BlockTables.unionLengthBound_le` with
`W.size + depth + 1 ≤ 3 * (log₂ m + 1)`; and `600 * C + 1800` rounds up the terms of
`diagonalBaseLength`, which sum to at most `(486 * C + 1506) * m ^ (13 / 400)`. -/
structure DiagonalRecordBounds {K D : Type} [Fintype D] (T : BlockTables K D)
    (C n wc m depth h W hdrBound : ℕ) : Prop where
  /-- The propagated width is at most `m`. -/
  width : (T.fieldGrowth + 1) ^ depth * (W + 1) ≤ m
  /-- Every claim coordinate is below `2 ^ m.log2`. -/
  copies : T.localCopyBound depth W < 2 ^ m.log2
  /-- The halo bound is at most `3 * C * m ^ (13 / 400)`. -/
  halo : (unionLengthBound T T.fieldGrowth depth W : ℝ) ≤ 3 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ)
  /-- The base bound is at most `(600 * C + 1800) * m ^ (13 / 400)`. -/
  base :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    (diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W) q wc hdrBound :
        ℝ) ≤ (600 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ)
  /-- The base records and halos of all layouts and outputs fit `(wc + 1) * n`. -/
  tables :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    2 ^ (depth * T.degrees.length) * T.outputBases depth h *
        (diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W) q wc
          hdrBound + unionLengthBound T T.fieldGrowth depth W) ≤ (wc + 1) * n

/-! ### Structural growth -/

/-- The base of the structural bounds: the largest of `BlockTables.growthBase`,
`2 * (T.fieldGrowth + 1)`, the layout factor `2 ^ T.degrees.length` and the next bases of one
block. -/
private def localGrowthBase {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  max T.growthBase (max (2 * (T.fieldGrowth + 1)) (max (2 ^ T.degrees.length) (T.nextBases 1)))

/-- `compileCeiling` is at most a constant of the tables times the width bound plus the word
bound plus one: each of its three terms is affine in these two bounds. -/
private theorem compileCeiling_le_mul {K D : Type} [Fintype D] (T : BlockTables K D)
    (k W Wd : ℕ) :
    compileCeiling T k W Wd ≤ (qtyValFactor T +
      (2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) * (2 ^ T.port + T.power + 1) +
      2 * ((T.degrees ++ [T.port]).map (2 ^ ·)).sum * (T.grid.power + 1)) *
        (T.fieldGrowth ^ k * (W + 1) +
          2 ^ (stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1)) + 1) := by
  dsimp only [compileCeiling, qtyCeiling]
  generalize T.fieldGrowth ^ k * (W + 1) = Wm
  generalize 2 ^ (stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1)) = Wo
  -- Each cap is at most its coefficient times `X = Wm + Wo + 1`.
  have cap (c : ℕ) : (Wm + 1) * c + Wo ≤ (c + 1) * (Wm + Wo + 1) := by
    have := Nat.mul_le_mul_left c (show Wm + 1 ≤ Wm + Wo + 1 by omega)
    rw [Nat.mul_comm (Wm + 1), Nat.add_mul, Nat.one_mul]
    omega
  have refresh : max (2 ^ T.port * Wm) ((Wm + 1) * T.power + Wo) ≤
      (2 ^ T.port + T.power + 1) * (Wm + Wo + 1) :=
    max_le ((Nat.mul_le_mul_left _ (show Wm ≤ Wm + Wo + 1 by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))) ((cap T.power).trans (Nat.mul_le_mul_right _
        (by rw [Nat.add_assoc]; exact Nat.le_add_left ..)))
  refine max_le (Nat.mul_le_mul_right _ (by omega))
    (max_le ?_ (Turing.MultiTapeTM.listMax_le fun i hi => ?_))
  · refine (Nat.mul_le_mul_left _ refresh).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hi : 2 ^ i ≤ ((T.degrees ++ [T.port]).map (2 ^ ·)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_mem_tail hi))
    refine (Nat.mul_le_mul (show 2 ^ i + 2 ^ i ≤ 2 * ((T.degrees ++ [T.port]).map (2 ^ ·)).sum
      by omega) (cap T.grid.power)).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The witness cap is at most a constant of the tables times `A ^ 4 * (W + 1)`, for
`A = localGrowthBase T ^ depth`. -/
private theorem localPadded_le_mul {K D : Type} [Fintype D] (T : BlockTables K D) :
    ∃ C : ℕ, ∀ depth W, localPadded T depth W ≤ C * (localGrowthBase T ^ depth) ^ 4 * (W + 1) := by
  set B := localGrowthBase T
  have hB : localGrowthBase T ≤ B := le_rfl
  simp only [localGrowthBase, max_le_iff] at hB
  obtain ⟨hG, hfgB, -, -⟩ := hB
  have h2B : 2 ≤ B := by omega
  let K_c := qtyValFactor T +
    (2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) * (2 ^ T.port + T.power + 1) +
    2 * ((T.degrees ++ [T.port]).map (2 ^ ·)).sum * (T.grid.power + 1)
  let C_ceil := K_c * (2 * (2 * (T.fieldGrowth + 1)) + 3)
  refine ⟨(blockOpsCountBound T.degrees + 2) * (1024 * (C_ceil + 1)), fun depth W => ?_⟩
  set A := B ^ depth
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hA2 : A ≤ A ^ 2 := Nat.le_self_pow (by decide) _
  have hfgA : T.fieldGrowth ^ depth ≤ A := Nat.pow_le_pow_left (by omega) depth
  have hWo : 2 ^ (stageBits T.fieldGrowth W + depth * Nat.clog 2 (T.fieldGrowth + 1)) ≤
      2 * (T.fieldGrowth + 1) * A * (2 * (W + 1)) := by
    rw [stageBits, pow_add, pow_add, Nat.mul_comm depth, pow_mul, mul_right_comm]
    have hg : 2 ^ Nat.clog 2 (T.fieldGrowth + 1) ≤ 2 * (T.fieldGrowth + 1) :=
      Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)
    exact Nat.mul_le_mul (Nat.mul_le_mul hg (Nat.pow_le_pow_left (hg.trans hfgB) depth))
      (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _))
  have hCeil : compileCeiling T depth W W ≤ C_ceil * A ^ 2 * (W + 1) := by
    refine (compileCeiling_le_mul T depth W W).trans ?_
    rw [show C_ceil * A ^ 2 * (W + 1) =
      K_c * ((2 * (2 * (T.fieldGrowth + 1)) + 3) * (A ^ 2 * (W + 1))) by ring]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ hA2)))
    linarith only [Nat.mul_le_mul_right (W + 1) hfgA, hWo,
      show 1 ≤ A * (W + 1) from Nat.mul_pos hA1 (Nat.succ_pos W)]
  have hOps : iterOpsCountBound T.degrees depth ≤ (blockOpsCountBound T.degrees + 2) * A ^ 2 :=
    (iterOpsCountBound_le_mul_pow h2B (T.divisor_le_iterationFactor.trans
      ((le_max_left ..).trans ((le_max_right ..).trans hG))) depth).trans
      (Nat.mul_le_mul (by omega) hA2)
  have h1 : compileCeiling T depth W W + 1 ≤ (C_ceil + 1) * (A ^ 2 * (W + 1)) := by
    nlinarith [Nat.mul_pos (Nat.pow_pos (n := 2) (by omega : 0 < A)) (Nat.succ_pos W)]
  calc localPadded T depth W
      ≤ ((blockOpsCountBound T.degrees + 2) * A ^ 2) *
        (1024 * ((C_ceil + 1) * (A ^ 2 * (W + 1)))) := by unfold localPadded; gcongr
    _ = _ := by ring

/-- The structural bounds at depth `depth` and input width `W`, for a factor `A` that may grow
with the depth and a coefficient `C` fixed by the tables. -/
private structure LocalStructureBounds {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth W A C : ℕ) : Prop where
  halo : unionLengthBound T T.fieldGrowth depth W ≤ C * A ^ 3 * (W.size + depth + 1)
  head : compactHeadSizeBound T depth W ≤ C * A ^ 7 * (W.size + depth + 1) ^ 4
  padded : localPadded T depth W ≤ C * A ^ 4 * (W + 1)
  copies : T.localCopyBound depth W ≤ C * A ^ 2 * (W + 1)
  width : (T.fieldGrowth + 1) ^ depth ≤ A
  divisor_le : divisor T.degrees ^ depth ≤ A
  layouts : 2 ^ (depth * T.degrees.length) ≤ A
  outputs : ∀ n, T.outputBases depth n ≤ n * A

/-- Every structural count is at most a constant of the tables times a small power of
`localGrowthBase T ^ depth` and a factor of the width. -/
private theorem exists_local_structural_bounds {K D : Type} [Fintype D] (T : BlockTables K D) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ depth W : ℕ,
      LocalStructureBounds T depth W (localGrowthBase T ^ depth) C := by
  set B := localGrowthBase T
  have hB : localGrowthBase T ≤ B := le_rfl
  simp only [localGrowthBase, max_le_iff] at hB
  obtain ⟨hG, hfgB, hlayB, hnbB⟩ := hB
  have hdivB : divisor T.degrees ≤ B :=
    T.divisor_le_iterationFactor.trans ((le_max_left ..).trans ((le_max_right ..).trans hG))
  obtain ⟨C_pad, hPad⟩ := localPadded_le_mul T
  let C_union := blockRowFactor T.port T.degrees * (8 + 2 ^ T.port * Fintype.card D) *
    (Nat.clog 2 (T.fieldGrowth + 1) + 1)
  let C_head := 65000 * T.compactHeadGrowthCoeff ^ 5
  let C_copy := 2 * (1 + shrinksMapCountBound T.degrees)
  set C := max 1 (max C_union (max C_head (max C_pad C_copy))) with hC
  have hmax := hC.ge
  simp only [max_le_iff] at hmax
  obtain ⟨h1, hUnion, hHead, hPadC, hCopy⟩ := hmax
  refine ⟨C, h1, fun depth W => ?_⟩
  set A := B ^ depth
  have hGA : T.growthBase ^ depth ≤ A := Nat.pow_le_pow_left hG depth
  refine ⟨(T.unionLengthBound_le T.fieldGrowth depth W).trans ?_,
    (T.compactHeadSizeBound_le depth W).trans ?_, (hPad depth W).trans ?_,
    (T.localCopyBound_le depth W).trans ?_, Nat.pow_le_pow_left (by omega) depth,
    Nat.pow_le_pow_left hdivB depth, ?_,
    fun n => T.outputBases_eq_mul_pow .. ▸ Nat.mul_le_mul_left n (Nat.pow_le_pow_left hnbB depth)⟩
  · have := Nat.pow_le_pow_left hGA 3
    gcongr
  · have := Nat.pow_le_pow_left hGA 7
    gcongr
  · gcongr
  · have := Nat.pow_le_pow_left hGA 2
    gcongr
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hlayB depth

/-! ### The bounds at one scale -/

/-- `x ≤ m ^ (1 / k)` whenever `x ^ k ≤ m` and `0 < k`. -/
private theorem le_rpow_of_pow_le {x k m : ℕ} (hk : 0 < k) (h : x ^ k ≤ m) :
    (x : ℝ) ≤ (m : ℝ) ^ (1 / (k : ℝ)) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast h

/-- The twentieth power of `2 ^ (m.log2 / 20)` is at most `m`, for `m > 0`. -/
private theorem two_pow_log2_div_pow_le {m : ℕ} (hm : 0 < m) : (2 ^ (m.log2 / 20)) ^ 20 ≤ m :=
  pow_mul 2 (m.log2 / 20) 20 ▸ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 20)).trans
    (Nat.log2_self_le (Nat.ne_of_gt hm))

/-- **Rounding the local clock keeps a fractional power.** If `n ^ ε ≤ 2 * m` and
`0 ≤ x ≤ 1`, then `n ^ (ε * x) / 2 ≤ m ^ x`. -/
theorem half_mul_rpow_mul_le_rpow {n m : ℕ} {ε x : ℝ} (h2m : (n : ℝ) ^ ε ≤ 2 * (m : ℝ))
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : (1 / 2 : ℝ) * (n : ℝ) ^ (ε * x) ≤ (m : ℝ) ^ x := by
  have h := Real.rpow_le_rpow (by positivity) h2m hx
  rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at h
  linarith only [h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) hx1) (by positivity))]

/-- With the root `m ≤ n ^ (1 / (d + 1))` and a coefficient `c ≤ m`, the processor bound
`c * (m ^ (1 / 4)) ^ d` is at most `n ^ 20`. -/
private theorem local_processor_time {n m c d : ℕ} (hm : 1 ≤ m) (hc : c ≤ m) (hmn : m ≤ n)
    (hfloor : (m : ℝ) ≤ (n : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ))) :
    (c : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ d ≤ (n : ℝ) ^ (20 : ℕ) := by
  calc
    _ ≤ (m : ℝ) * (m : ℝ) ^ d := mul_le_mul (Nat.cast_le.mpr hc) (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hm) (by norm_num)) d)
      (by positivity) (by positivity)
    _ = (m : ℝ) ^ (d + 1) := (pow_succ' _ _).symm
    _ ≤ ((n : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ))) ^ (d + 1) := by gcongr
    _ = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
        Real.rpow_one]
    _ ≤ _ := le_self_pow₀ (Nat.one_le_cast.mpr (hm.trans hmn)) (by decide)

/-- A count of at most `C * A ^ k * (W + 1)` with `k ≤ 4` is at most `C * m ^ (1 / 5)`, when
`A ≤ m ^ (1 / 800)` and `W + 1 ≤ m ^ (1 / 8)`. -/
private theorem le_mul_rpow_fifth {m x C A W k : ℕ} (hm1 : (1 : ℝ) ≤ m) (hk : k ≤ 4)
    (hA : (A : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ)) (hPort : ((W + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8⁻¹ : ℝ))
    (hx : x ≤ C * A ^ k * (W + 1)) : (x : ℝ) ≤ (C : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) := by
  have hApow : (A : ℝ) ^ k ≤ (m : ℝ) ^ ((k : ℝ) / 800) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hA k).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  calc (x : ℝ) ≤ (C : ℝ) * (A : ℝ) ^ k * ((W + 1 : ℕ) : ℝ) := by exact_mod_cast hx
    _ ≤ (C : ℝ) * ((m : ℝ) ^ ((k : ℝ) / 800) * (m : ℝ) ^ (8 : ℝ)⁻¹) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hApow hPort (by positivity)
          (by positivity)) (Nat.cast_nonneg _)
    _ ≤ _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hm1)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1
          (by linarith only [show (k : ℝ) ≤ 4 by exact_mod_cast hk])) (Nat.cast_nonneg _)

/-- The halo and the encoded head have the exponent `13 / 400` of the clock, when
`A ≤ m ^ (1 / 800)` and `(m.log2 + 1) ^ 5 ≤ m ^ (1 / 80)`. -/
private theorem record_sizes {K D : Type} [Fintype D] (T : BlockTables K D) {m depth W C A : ℕ}
    (hm1 : (1 : ℝ) ≤ m) (hW : W + 1 ≤ m) (hDepth : depth ≤ m.log2 + 1)
    (hAR : (A : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hLog5 : ((m.log2 + 1 : ℕ) : ℝ) ^ 5 ≤ (m : ℝ) ^ (1 / 80 : ℝ))
    (hUnion : unionLengthBound T T.fieldGrowth depth W ≤ C * A ^ 3 * (W.size + depth + 1))
    (hHead : compactHeadSizeBound T depth W ≤ C * A ^ 7 * (W.size + depth + 1) ^ 4) :
    (unionLengthBound T T.fieldGrowth depth W : ℝ) ≤ 3 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) ∧
    ((compactHeadSizeBound T depth W * (W.size + 1) : ℕ) : ℝ) ≤
      243 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) := by
  have hw : W.size ≤ m.log2 + 1 := Nat.size_le.mpr ((show W < m by omega).trans Nat.lt_log2_self)
  let L : ℝ := ((m.log2 + 1 : ℕ) : ℝ)
  let S : ℝ := ((W.size + depth + 1 : ℕ) : ℝ)
  have hS : S ≤ 3 * L := by
    dsimp only [S, L]
    exact_mod_cast (by omega : W.size + depth + 1 ≤ 3 * (m.log2 + 1))
  -- Both records have at most sixteen factors of `A` and five logarithmic factors.
  have bound (k : ℕ) (hk : k ≤ 16) {s c : ℝ} (hs : 0 ≤ s)
      (hc : s ≤ c * (m : ℝ) ^ (1 / 80 : ℝ)) :
      (C : ℝ) * (A : ℝ) ^ k * s ≤ c * C * (m : ℝ) ^ (13 / 400 : ℝ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) hAR k).trans
      (pow_le_pow_right₀ (Real.one_le_rpow hm1 (by norm_num)) hk)) (Nat.cast_nonneg C)) hc hs
      (by positivity)).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (13 / 400 : ℝ) = 1 / 800 * (16 : ℕ) + 1 / 80 by norm_num,
        Real.rpow_add (zero_lt_one.trans_le hm1)]
      ring
  refine ⟨le_trans (show (unionLengthBound T T.fieldGrowth depth W : ℝ) ≤
      (C : ℝ) * (A : ℝ) ^ 3 * S by dsimp only [S]; exact_mod_cast hUnion)
    (bound 3 (by decide) (by positivity)
      (hS.trans (mul_le_mul_of_nonneg_left ((le_self_pow₀
        (Nat.one_le_cast.mpr (Nat.succ_pos m.log2)) (by decide : 5 ≠ 0)).trans hLog5)
        (by norm_num)))), ?_⟩
  have hSize : S ^ 4 * ((W.size + 1 : ℕ) : ℝ) ≤ 243 * (m : ℝ) ^ (1 / 80 : ℝ) := by
    have hWord : ((W.size + 1 : ℕ) : ℝ) ≤ 3 * L := by grind
    calc _ ≤ (3 * L) ^ 4 * (3 * L) := by gcongr
      _ = 243 * L ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog5 (by norm_num)
  refine le_trans ?_ (bound 7 (by decide) (by positivity) hSize)
  rw [Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by dsimp only [S]; exact_mod_cast hHead) (by positivity)

/-- The base bound, with the headers and the seed table, has the exponent `13 / 400` of the
clock. -/
private theorem base_length_le {K D : Type} [Fintype D] (T : BlockTables K D)
    {wc hdrBound m depth W C padded qDir : ℕ} (hm : (1 : ℝ) ≤ m)
    (hdiv : ((divisor T.degrees ^ depth : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hLog : ((m.log2 + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 80 : ℝ))
    (hw : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ))
    (hp : padded ≤ m) (hq : qDir ≤ m.log2 + 1)
    (hh : ((4 * hdrBound + 8 : ℕ) : ℝ) ≤ (m : ℝ) ^ (13 / 400 : ℝ))
    (hHead : ((compactHeadSizeBound T depth W * (W.size + 1) : ℕ) : ℝ) ≤
      243 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ)) :
    (diagonalBaseLength T depth W W.size (clockRoot m) m padded qDir wc hdrBound : ℝ) ≤
      (600 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ) := by
  let z := (m : ℝ) ^ (13 / 400 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hm (by norm_num)
  have grow : (m : ℝ) ^ (1 / 80 : ℝ) ≤ z := Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hroot : (clockRoot m : ℝ) ≤ z + z := (clockRoot_le m).trans
    (add_le_add (Real.rpow_le_rpow_of_exponent_le hm (by norm_num)) hz)
  have hSz : ((m.size + padded.size + qDir : ℕ) : ℝ) ≤ ((3 * (m.log2 + 1) : ℕ) : ℝ) := by
    have := Nat.size_le.mpr (Nat.lt_log2_self (n := m))
    have := Nat.size_le_size hp
    exact_mod_cast (by omega : m.size + padded.size + qDir ≤ 3 * (m.log2 + 1))
  have hSeeds : ((divisor T.degrees ^ depth : ℕ) : ℝ) *
      (2 * (2 * ((wc : ℝ) + 1) + 1 + ((wc : ℝ) + 1)) + 1) ≤ 15 * z := by
    push_cast at hw
    refine (mul_le_mul hdiv (show 2 * (2 * ((wc : ℝ) + 1) + 1 + ((wc : ℝ) + 1)) + 1 ≤
          15 * (m : ℝ) ^ (1 / 80 : ℝ) by
        linarith only [hw, Real.one_le_rpow hm (by norm_num : (0 : ℝ) ≤ 1 / 80)])
      (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hm)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
      (by norm_num)
  unfold diagonalBaseLength
  cast_linarith only [hroot, hSz, hLog, hw, hh, hHead, hSeeds, grow, hz,
    show 0 ≤ (C : ℝ) * z by positivity]

/-- The base records and halos of all layouts and outputs fit `(wc + 1) * n`: the layouts and the
outputs per layout are at most `A` and `(wc + 1) * A`, and `A ^ 2` times the base and the halo is
at most `m ≤ n`. -/
private theorem table_bound {n m wc C A layouts outB base halo : ℕ}
    (hm : (1 : ℝ) ≤ m) (hmn : m ≤ n) (hl : layouts ≤ A) (ho : outB ≤ (wc + 1) * A)
    (hA : (A : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hb : (base : ℝ) ≤ (600 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hh : (halo : ℝ) ≤ 3 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hRoom : (603 * (C : ℝ) + 1800) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ)) :
    layouts * outB * (base + halo) ≤ (wc + 1) * n := by
  have hA2 : (A : ℝ) ^ 2 ≤ (m : ℝ) ^ ((2 : ℝ) / 800) := by
    rw [show (2 : ℝ) / 800 = 1 / 800 * (2 : ℕ) by norm_num, Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA 2
  have hVolume : A ^ 2 * (base + halo) ≤ m := (Nat.cast_le (α := ℝ)).mp <| by
    rw [Nat.cast_mul, Nat.cast_pow]
    refine (mul_le_mul hA2 (show ((base + halo : ℕ) : ℝ) ≤
        (603 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ) by
      rw [Nat.cast_add]
      linarith only [hb, hh]) (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hm)]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
      (by positivity)).trans (hRoom.trans (Real.rpow_le_self_of_one_le hm (by norm_num)))
  calc _ ≤ A * ((wc + 1) * A) * (base + halo) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl ho)
    _ = (wc + 1) * (A ^ 2 * (base + halo)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hVolume.trans hmn)

/-- The records at one scale: given the structural bounds at `A = localGrowthBase T ^ depth`,
with `A ≤ m ^ (1 / 800)`, a port `W + 1 ≤ m ^ (1 / 8)` and the room
`(603 * C + 1800) * m ^ (1 / 5) ≤ m ^ (1 / 4)`, the record bounds hold at the clock `m`. -/
private theorem records_of_scale {K D : Type} [Fintype D] (T : BlockTables K D)
    {C n wc m depth h W hdrBound : ℕ}
    (growth : LocalStructureBounds T depth W (localGrowthBase T ^ depth) C)
    (hm1 : (1 : ℝ) ≤ m) (hmn : m ≤ n)
    (hA : ((localGrowthBase T ^ depth : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hPort : ((W + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8⁻¹ : ℝ))
    (hLog5 : ((m.log2 + 1 : ℕ) : ℝ) ^ 5 ≤ (m : ℝ) ^ (1 / 80 : ℝ))
    (hHdr : ((4 * hdrBound + 8 : ℕ) : ℝ) ≤ (m : ℝ) ^ (13 / 400 : ℝ))
    (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ)) (hh : h ≤ wc + 1)
    (hRoom : (603 * (C : ℝ) + 1800) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ)) :
    DiagonalRecordBounds T C n wc m depth h W hdrBound := by
  set A := localGrowthBase T ^ depth
  have hm0 : 0 < m := by exact_mod_cast zero_lt_one.trans_le hm1
  have hFifth : (C : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ m := (le_trans (by
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) m) (1 / 5 : ℝ),
      Nat.cast_nonneg (α := ℝ) C]) hRoom).trans (Real.rpow_le_self_of_one_le hm1 (by norm_num))
  have hScaled : A * (W + 1) ≤ m := (Nat.cast_le (α := ℝ)).mp <| by
    rw [Nat.cast_mul]
    refine (mul_le_mul hA hPort (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_self_of_one_le hm1 (by norm_num)
  have hwidth := (Nat.mul_le_mul_right _ growth.width).trans hScaled
  have hW : W + 1 ≤ m := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))).trans hwidth
  have hfg : 0 < T.fieldGrowth := by unfold fieldGrowth; positivity
  have hDepth : depth ≤ m.log2 + 1 := ((Nat.le_log2 hm0.ne').mpr
    ((Nat.pow_le_pow_left (by omega) depth).trans ((Nat.le_mul_of_pos_right _
      (Nat.succ_pos W)).trans hwidth))).trans (Nat.le_succ _)
  have hq : Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) ≤ m.log2 + 1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.succ_le_of_lt (lt_of_le_of_lt
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) depth)).trans hwidth)
      Nat.lt_log2_self))
  have hLog1 := (le_self_pow₀ (Nat.one_le_cast.mpr (Nat.succ_pos m.log2))
    (by decide : 5 ≠ 0)).trans hLog5
  obtain ⟨hUnionR, hHeadR⟩ := record_sizes T hm1 hW hDepth hA hLog5 growth.halo growth.head
  have hBaseR := base_length_le T hm1 (((Nat.cast_le (α := ℝ)).mpr growth.divisor_le).trans hA)
    hLog1 hWc (Nat.cast_le.mp ((le_mul_rpow_fifth hm1 le_rfl hA hPort growth.padded).trans
      hFifth)) hq hHdr hHeadR
  refine ⟨hwidth, ?_, hUnionR, hBaseR, ?_⟩
  · have hTwice : 2 * T.localCopyBound depth W ≤ m := by
      have hc := le_mul_rpow_fifth hm1 (by decide : 2 ≤ 4) hA hPort growth.copies
      have := Real.rpow_le_self_of_one_le hm1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) m) (1 / 5 : ℝ)
      exact_mod_cast (show (2 * T.localCopyBound depth W : ℝ) ≤ m by
        nlinarith [Nat.cast_nonneg (α := ℝ) C])
    exact Nat.lt_of_mul_lt_mul_left <| hTwice.trans_lt (pow_succ' 2 m.log2 ▸ Nat.lt_log2_self)
  · exact table_bound hm1 hmn growth.layouts ((growth.outputs h).trans
      (Nat.mul_le_mul_right A hh)) hA hBaseR hUnionR hRoom

/-- The room of the jobs at one scale: with the record bounds, the structural bounds at
`A = localGrowthBase T ^ depth ≤ m ^ (1 / 800)`, a port `W + 1 ≤ m ^ (1 / 8)`, the room
`K * m ^ (1 / 5) ≤ m ^ (1 / 4)` for the job constant `K` and `m ^ (1 / 4)` within `n.sqrt` and the
processor bound, the jobs have room at the clock `m`. -/
private theorem jobRoom_of_scale {K D : Type} [Fintype D] (T : BlockTables K D)
    {C card n wc m depth h W rV hdrBound c_loc d_loc : ℕ}
    (growth : LocalStructureBounds T depth W (localGrowthBase T ^ depth) C)
    (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) (hm1 : (1 : ℝ) ≤ m)
    (hA : ((localGrowthBase T ^ depth : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hPort : ((W + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8⁻¹ : ℝ))
    (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ)) (hC : 1 ≤ C)
    (hKM : ((5000 * C * (rV + card + 2 ^ T.degrees.headD T.port + 200) : ℕ) : ℝ) *
      (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ))
    (hSqrt : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (n.sqrt : ℝ))
    (hCloc : (c_loc : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ d_loc ≤ (n : ℝ) ^ (20 : ℕ)) :
    DiagonalJobRoom T card depth W rV wc m hdrBound c_loc d_loc n := by
  set A := localGrowthBase T ^ depth
  have hm0 := zero_lt_one.trans_le hm1
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hK (c : ℝ) (hc : c ≤ ((5000 * C * (rV + card + 2 ^ T.degrees.headD T.port + 200) : ℕ) : ℝ)) :
      c * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans hKM
  have up {a x y : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) : a * (m : ℝ) ^ x ≤ a * (m : ℝ) ^ y :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 hxy) ha
  have hPadR : (localPadded T depth W : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
    (le_mul_rpow_fifth hm1 le_rfl hA hPort growth.padded).trans (hK C (by
      cast_nlinarith [Nat.cast_nonneg (α := ℝ) rV, Nat.cast_nonneg (α := ℝ) card,
        (by positivity : (0 : ℝ) ≤ 2 ^ T.degrees.headD T.port)]))
  have h2q : ((2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) : ℕ) : ℝ) ≤
      4 * (m : ℝ) ^ (1 / 5 : ℝ) := by
    have hcast : ((2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) : ℕ) : ℝ) ≤
        2 * ((A : ℝ) * ((W + 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)).trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left (Nat.le_succ _) depth).trans growth.width))))
    have hProd : (A : ℝ) * ((W + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 5 : ℝ) := by
      refine (mul_le_mul hA hPort (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add hm0]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    linarith only [hcast, hProd, Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  have hJob := diagonalJobLength_add_one_le T (rV := rV) (card := card)
    (show ((2 ^ (m.log2 / 20) : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ) by
      simpa [Nat.log2_eq_log_two, one_div] using
        Nat.two_pow_log_div_le_rpow (by exact_mod_cast hm0.ne' : m ≠ 0) 20)
    (hWc.trans (up (by norm_num) (by norm_num))) (records.base.trans (up (by positivity)
      (by norm_num))) (records.halo.trans (up (by positivity) (by norm_num))) h2q
    (hK _ (by cast_nlinarith [Nat.cast_nonneg (α := ℝ) rV, Nat.cast_nonneg (α := ℝ) card,
      (by positivity : (0 : ℝ) ≤ 2 ^ T.degrees.headD T.port)]))
  refine ⟨le_clockRoot_pow_ten hPadR, (Nat.cast_le (α := ℝ)).mp
    ((Nat.cast_le.mpr (Nat.le_succ _)).trans (hJob.trans hSqrt)), ?_⟩
  exact_mod_cast (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJob d_loc)
    (Nat.cast_nonneg c_loc)).trans hCloc

/-! ### The schedule -/

/-- **The local-room schedule of the diagonal verifier.** Fix the tables `T`, the claim length
`card`, a `threshold`, the processor constants `c_loc` and `d_loc`, the register count `rV` and the
header bound `hdrBound`, and let `ε = 1 / (d_loc + 1)`. There are a constant `C`, a depth divisor
and `η > 0` such that for every reservation exponent `0 < ρ < η` and every large `n`, at the local
clock `m = ⌊n ^ ε⌋₊`, the lane bits `low = m.log2 / 20` and the depth
`depth = ⌈log₂ m / divisor⌉₊`, and for every `0 ≤ b ≤ 1`, with the bucket clock
`U = ⌈R * n ^ (1 + b)⌉₊`, its `h` lane bits, the bus width `kBus` of the clock `U` and the port
width `W`: `threshold ≤ m`, the depth is positive, some suffix has `h` input lanes, the depth
saves `m ^ (1 / divisor)`, the private bucket has `BorderBucketBounds`, the local jobs have room
(`DiagonalJobRoom`) and the records have the bounds `DiagonalRecordBounds` with the constant
`C`. -/
theorem exists_localRoom_schedule {K D : Type} [Fintype D] (T : BlockTables K D)
    (card threshold c_loc d_loc rV hdrBound : ℕ) :
    let ε : ℝ := 1 / ((d_loc + 1 : ℕ) : ℝ)
    ∃ C divisor : ℕ, 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let wc := ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊
        let m := ⌊(n : ℝ) ^ ε⌋₊
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := Butterfly.laneBits (2 * U) low
          let kBus := RowAdjacency.busWidth 115 wc 0 U
          let W := PhysicalBucket.inputPortSize h low 115 kBus wc
          threshold ≤ m ∧ 0 < depth ∧ (∃ suffix, T.inputLanes suffix depth = h) ∧
          (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧ BorderBucketBounds m h low kBus wc ∧
          DiagonalJobRoom T card depth W rV wc m hdrBound c_loc d_loc n ∧
          DiagonalRecordBounds T C n wc m depth h W hdrBound := by
  intro ε
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos d_loc) (by positivity)
  obtain ⟨divisor, hDiv, η₀, hη₀, hSched⟩ := exists_borderBucketBounds (localGrowthBase T)
    (BinaryLane.laneBits T.port 0 T.degrees) threshold 40 hε
  obtain ⟨C, hC1, hStruct⟩ := exists_local_structural_bounds T
  obtain ⟨η₁, hη₁, hWordCost⟩ := exists_word_cost_threshold (b := ε / 80) (by positivity)
    (cost := fun w => w + 1) (by fun_prop)
  have hGrowM : Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ ε⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
  let K_job : ℕ := 5000 * C * (rV + card + 2 ^ T.degrees.headD T.port + 200)
  refine ⟨C, divisor, hDiv, min η₀ η₁, lt_min hη₀ hη₁, fun ρ hρ hη => ?_⟩
  filter_upwards [hSched ρ hρ (hη.trans_le (min_le_left ..)),
    hWordCost ρ hρ (hη.trans_le (min_le_right ..)),
    hGrowM.eventually (eventually_mul_rpow_le_rpow (a := 1 / 5) (b := 1 / 4) (by norm_num) K_job),
    hGrowM.eventually (eventually_mul_rpow_le_rpow (a := 1 / 4) (b := 1 / 2) (by norm_num) 2),
    hGrowM.eventually (Nat.eventually_mul_log_add_pow_le_rpow Nat.one_lt_two 0 1 5
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 80)),
    hGrowM.eventually (eventually_mul_rpow_le_rpow (a := 0) (b := 13 / 400) (by norm_num)
      (4 * hdrBound + 8 : ℕ)),
    hGrowM.eventually_ge_atTop (max 1 c_loc)] with n hSc hWc hKM hHalf hLog hHdr hLarge
  intro R wc m low depth b hb0 hb1 U h kBus W
  have hfl := floor_rpow_localClock hε.ne' hε1 n
  obtain ⟨hTh, hDepth, hLanes, hAmp, hSav, hPort, hProf⟩ := by
    simpa only [Nat.sub_zero] using hSc m hfl.1 hfl.2 b hb0 hb1 0
  have hm : 1 ≤ m := (le_max_left ..).trans hLarge
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hA : ((localGrowthBase T ^ depth : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ) := by
    simpa using le_rpow_of_pow_le (k := 800) (by decide) <|
      calc (localGrowthBase T ^ depth) ^ 800 = (localGrowthBase T ^ (40 * depth)) ^ 20 := by ring
        _ ≤ m := (Nat.pow_le_pow_left hAmp 20).trans (two_pow_log2_div_pow_le hm)
  have hLog5 : ((m.log2 + 1 : ℕ) : ℝ) ^ 5 ≤ (m : ℝ) ^ (1 / 80 : ℝ) := by
    simpa only [Nat.log2_eq_log_two, Nat.add_zero, Nat.cast_add, Nat.cast_one, one_mul] using hLog
  rw [Real.rpow_zero, mul_one] at hHdr
  have hWc_m : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ) := by
    have h := half_mul_rpow_mul_le_rpow (by linarith only [hfl.1, hm1] : (n : ℝ) ^ ε ≤ 2 * m)
      (by norm_num : (0 : ℝ) ≤ 1 / 80) (by norm_num)
    rw [show ε * (1 / 80 : ℝ) = ε / 80 by ring] at h
    linarith only [hWc, h]
  have hSqrt : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (n.sqrt : ℝ) := by
    rw [two_mul, ← Real.sqrt_eq_rpow] at hHalf
    linarith only [Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 1 / 4), hHalf,
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hfl.2)).trans Real.real_sqrt_le_nat_sqrt_succ]
  have hRoom : (603 * (C : ℝ) + 1800) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_right (by
      unfold K_job
      cast_nlinarith only [show (1 : ℝ) ≤ C by exact_mod_cast hC1, Nat.cast_nonneg (α := ℝ) rV,
        Nat.cast_nonneg (α := ℝ) card, (by positivity : (0 : ℝ) ≤ 2 ^ T.degrees.headD T.port)])
      (by positivity)).trans hKM
  have growth := hStruct depth W
  have records := records_of_scale T growth hm1 hfl.2 hA hPort hLog5 hHdr hWc_m
    ((Nat.le_add_right h low).trans hProf.clockWidth) hRoom
  exact ⟨hTh, hDepth, ⟨_, (T.inputLanes_eq _ depth).trans (Nat.add_sub_of_le hLanes)⟩, hSav, hProf,
    jobRoom_of_scale T growth records hm1 hA hPort hWc_m hC1 hKM hSqrt
      (local_processor_time hm ((le_max_right ..).trans hLarge) hfl.2
        (Nat.floor_le (by positivity))),
    records⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
