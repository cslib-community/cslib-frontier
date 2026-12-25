/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyCapacity
public import CslibFrontier.Computability.WordRAM.Trace.ProgramTapeWords
public import CslibFrontier.Computability.WordRAM.Trace.RowClock
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordWidth
import CslibFrontier.Computability.WordRAM.Trace.PublicGraphSize
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The private bucket verifier at a local clock

In the proof of Theorem 14.1(2) of [OpenAI2026HamiltonianPermanent], the larger public clock
`U` is routed on a butterfly whose rows are grouped into buckets of `2 ^ low` rows, and a
logarithmic number `depth` of compressor blocks shrinks the positions. A fixed private program,
the bucket verifier of the linked coefficient program, checks each final position within `n ^ 2`
cells and ticks, on a word of `2 * w + 16` bits.

This file fixes the depth and checks every dimension of that private program. The
reservation `R = 2 ^ ⌈n ^ ρ⌉`, the word width `w = ⌈20 log₂ (n R)⌉` and the clock `U` stay at the
ambient order `n`. The bucket size `low = log₂ m / 20`, the depth and the private budgets move to
any local clock `m` with `n ^ ε ≤ m + 1` and `m ≤ n`. Taking `ε = 1` and `m = n` gives the
ambient bounds; `floor_rpow_localClock` shows that `⌊n ^ ε⌋` is such a clock.

## Main definitions

* `BorderBucketBounds`: the word, address, time and space bounds that the private bucket
  verifier needs at a clock.

## Main results

* `exists_borderBucketBounds`: for every amplification and lane bits per level there is a depth
  divisor such that, for small enough reservation exponents and large `n`, the depth fits the
  lanes and the bucket, and `BorderBucketBounds` holds at every local clock.
* `floor_rpow_localClock`: `⌊n ^ ε⌋₊` is a local clock when `ε ≠ 0` and `ε ≤ 1`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows”, “Choosing the shared bits” and
  “Checking the private counts” (pp. 61–63)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Filter Real Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.PhysicalBucket Butterfly.Chronological.Fetch

/-- The dimensions that the private bucket verifier of the fixed linked coefficient program
needs at clock `n`, for a grid with `h` lane bits and `2 ^ low` rows per bucket, a row bus of
`k` bits and a public word of `w` bits. -/
structure BorderBucketBounds (n h low k w : ℕ) : Prop where
  /-- The port buffers and cursor temporaries fit the public word. -/
  geometry : Fits w (8 * inputPortSize h low 115 k w + 2 * (h + low))
  /-- The physical clock index is at most one bit wider than the public word. -/
  clockWidth : h + low ≤ w + 1
  /-- The physical row bus uses at most five extra bits. -/
  busWidth : k ≤ w + 5
  /-- The expanded entry header fits. -/
  inputBase_le : inputBase ≤ 2 ^ w
  /-- The serialized instruction array fits. -/
  programLength : 4 * (program.map Jobs.Instruction.native).length ≤ 2 ^ w
  /-- Every opcode and operand fits the private word. -/
  opcodes : ∀ ins ∈ program.map Jobs.Instruction.native,
    FitsFields (2 * w + 16) (fields (some ins))
  /-- The expanded header, ports, clipped advice and code fit the native budget. -/
  cells : inputBase + 6 * inputPortSize h low 115 k w +
      4 * (program.map Jobs.Instruction.native).length ≤ n ^ 2
  /-- The uniform bucket verification clock fits the native budget. -/
  ticks : 3878 + 3000 * (117 * inputPortSize h low 115 k w) ≤ n ^ 2
  /-- The private word width plus one bit is at most the clock. -/
  wordWidth : 2 * w + 17 ≤ n

/-- A depth `⌈log₂ n / divisor⌉` with a fixed divisor: the power `base ^ depth` fits in one
bucket of `2 ^ (log₂ n / 20)` rows, `lanes` lane bits per level plus the bucket bits fit in
`log₂ n`, and the depth is positive and saves the power `n ^ (1 / divisor)`. -/
private theorem exists_depth_divisor (base lanes : ℕ) :
    ∃ divisor : ℕ, 0 < divisor ∧ ∀ᶠ n : ℕ in atTop,
      let low := n.log2 / 20
      let depth := ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊
      0 < depth ∧ base ^ depth ≤ 2 ^ low ∧ depth * lanes + low ≤ n.log2 ∧
        (n : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth := by
  let scale := max 1 (max (Nat.clog 2 base) lanes)
  have hScale : 1 ≤ scale := le_max_left ..
  refine ⟨40 * scale, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ (40 * scale))] with n large
  intro low depth
  have hn : 2 ≤ n := (Nat.one_lt_two_pow (by omega)).trans_le large
  have hl : 40 * scale ≤ n.log2 := (Nat.le_log2 (by omega)).mpr large
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqR : (0 : ℝ) < ((40 * scale : ℕ) : ℝ) := by exact_mod_cast (show 0 < 40 * scale by omega)
  have hDepth : depth ≤ n.log2 / (40 * scale) + 1 := by
    have h := Nat.ceil_le_floor_add_one (logb 2 (n : ℝ) / ((40 * scale : ℕ) : ℝ))
    rwa [Nat.floor_div_natCast, show ⌊logb 2 (n : ℝ)⌋₊ = n.log2 by
      simpa [Nat.log2_eq_log_two] using natFloor_logb_natCast 2 n] at h
  have hProduct : depth * (40 * scale) ≤ 2 * n.log2 := (Nat.mul_le_mul_right _ hDepth).trans (by
    rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self n.log2 (40 * scale); omega)
  have hScaleDepth : scale * depth ≤ low := by
    have : depth * (40 * scale) = 40 * (scale * depth) := by ring
    omega
  have hLanes : depth * lanes ≤ scale * depth :=
    (Nat.mul_le_mul_left _ ((le_max_right ..).trans (le_max_right ..))).trans_eq (Nat.mul_comm ..)
  have hBase : base ≤ 2 ^ scale := (Nat.le_pow_clog (by decide) base).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_left ..).trans (le_max_right ..)))
  refine ⟨Nat.ceil_pos.mpr (div_pos (logb_pos (by norm_num) (by exact_mod_cast hn)) hqR), ?_,
    by omega, ?_⟩
  · exact (Nat.pow_le_pow_left hBase _).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hScaleDepth)
  · calc
      _ = (2 : ℝ) ^ (logb 2 (n : ℝ) / ((40 * scale : ℕ) : ℝ)) := by
        rw [div_eq_mul_inv, rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hnR]
      _ ≤ (2 : ℝ) ^ (depth : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := rpow_natCast _ _

private theorem pow_cube_le_two_pow (j : ℕ) (hj : 50 ≤ j) : 4096 * (2 * j + 7) ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    calc
      _ ≤ 4096 * (2 * j + 7) ^ 3 * 2 := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj
        ring_nf
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- The four port buffers and two cursor temporaries fit the public word once a bucket uses at
most half of its bits. -/
private theorem buffers_fit {D w low d : ℕ} (hw : 115 ≤ w) (hl : 2 * low ≤ w)
    (hd : d ≤ w + 1) (bound : D ≤ 256 * 2 ^ low * (w + 6) ^ 3) : Fits w (8 * D + 2 * d) := by
  have dw : d ≤ 2 ^ low * (w + 6) ^ 3 := calc
    d ≤ (w + 6) ^ 3 :=
      hd.trans ((by omega : w + 1 ≤ w + 6).trans (le_self_pow₀ (by omega) (by decide)))
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)
  have hD : D ≤ 256 * (2 ^ low * (w + 6) ^ 3) := bound.trans_eq (by ring)
  have exp : 4096 * (2 ^ low * (w + 6) ^ 3) ≤ 2 ^ w := calc
    _ = 2 ^ low * (4096 * (w + 6) ^ 3) := by ring
    _ ≤ 2 ^ low * (4096 * (2 * (w / 2) + 7) ^ 3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
    _ ≤ 2 ^ low * 2 ^ (w / 2) := Nat.mul_le_mul_left _ (pow_cube_le_two_pow _ (by omega))
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  change 8 * D + 2 * d < 2 ^ w
  have := Nat.two_pow_pos w
  generalize 2 ^ low * (w + 6) ^ 3 = A at dw hD exp
  omega

/-- The border grid at a local clock `m ≤ n`: the word has at least `115` bits and holds `n`, a
bucket uses at most half of the word, the clock index and the row bus fit the word, and `log₂ m`
fits the clock index. -/
private theorem local_grid_bounds {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {n R m : ℕ} (aux : ℕ)
    (hn : 2 ^ 115 ≤ n) (hR : 0 < R) (hm : 1 ≤ m) (hmn : m ≤ n) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let low := m.log2 / 20
    let h := laneBits (2 * U) low
    let t := U - aux
    115 ≤ w ∧ n < 2 ^ w ∧ 2 * low ≤ w ∧ h + low ≤ w + 1 ∧
      RowAdjacency.busWidth 115 w 0 t ≤ w + 5 ∧ m.log2 ≤ h + low := by
  intro U w low h t
  have hu : Fits w U := NativeVerifier.fits_border_clock (by omega) hb'
  have hRn : R * n ≤ U := by
    refine Nat.cast_le.mp ((?_ : ((R * n : ℕ) : ℝ) ≤ R * n ^ (1 + b)).trans (Nat.le_ceil _))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    push_cast
    exact mul_le_mul_of_nonneg_left (self_le_rpow_of_one_le hn1 (by linarith)) (Nat.cast_nonneg R)
  have hnU : n ≤ U := (Nat.le_mul_of_pos_left n hR).trans hRn
  have hw : 115 ≤ w :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hn.trans (hnU.trans hu.le))
  have hmLog : 2 ^ m.log2 ≤ U := (Nat.log2_self_le (by omega)).trans (hmn.trans hnU)
  have capacity : 2 * U ≤ 2 ^ (h + low) := (capacity_laneBits (2 * U) low).1
  have hlLow : 2 * low ≤ w := by
    have := (Nat.log2_lt (by omega)).mpr (hmn.trans_lt (hnU.trans_lt hu))
    omega
  refine ⟨hw, hnU.trans_lt hu, hlLow, (position_budget hu.le ((Nat.pow_le_pow_right (by decide)
      (Nat.div_le_self ..)).trans hmLog)).1, PublicCount.busWidth_le_word 115 w 0 t
      (hw.trans_lt Nat.lt_two_pow_self) (fits_zero _) (hu.of_le (Nat.sub_le ..)), ?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hmLog.trans ((by omega : U ≤ 2 * U).trans capacity))

/-- The bounds `BorderBucketBounds` from the dimensions of the grid: the bucket uses at most half
of the word, the clock index and the row bus fit the word, the fixed program fits the word, and the
port fits the clock `m`. -/
private theorem borderBucketBounds_of_le {m h low k w : ℕ} (hw : 115 ≤ w) (hl : 2 * low ≤ w)
    (hClockWidth : h + low ≤ w + 1) (hk : k ≤ w + 5)
    (hProgram : Fits w (4 * (program.map Jobs.Instruction.native).length))
    (hOperand : Fits w (maxOperand (program.map Jobs.Instruction.native)))
    (hm : 355000 + 4 * (program.map Jobs.Instruction.native).length ≤ m)
    (hPort : inputPortSize h low 115 k w + 1 ≤ m) (hWordWidth : 2 * w + 17 ≤ m) :
    BorderBucketBounds m h low k w := by
  have hSquare : 355000 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hPortSquare : (inputPortSize h low 115 k w + 1) * m ≤ m ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ hPort
  refine ⟨buffers_fit hw hl hClockWidth (inputPortSize_le hClockWidth hk), hClockWidth, hk,
    (by decide : inputBase ≤ 2 ^ 115).trans (Nat.pow_le_pow_right (by decide) hw),
    hProgram.le, fitsFields_of_maxOperand (by omega) (hOperand.mono (by omega)), ?_, ?_,
    hWordWidth⟩ <;> nlinarith

/-- A port with at most `256 * 2 ^ low * (w + 6) ^ 3` bits, for the bucket bits
`low = log₂ m / 20`, has fewer than `m ^ (1 / 8)` bits once the word cost
`16448 * (w + 6) ^ 3 * (w + 1)` is at most `n ^ (3 ε / 80)` and `n ^ (ε / 2) ≤ m`. -/
private theorem port_le_rpow {n m w D : ℕ} {ε : ℝ} (hm : 1 ≤ m)
    (hD : D ≤ 256 * 2 ^ (m.log2 / 20) * (w + 6) ^ 3)
    (hCost : ((16448 * (w + 6) ^ 3 * (w + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 * ε / 80))
    (hxm : (n : ℝ) ^ (ε / 2) ≤ m) : ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hCostLocal : ((16448 * (w + 6) ^ 3 * (w + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 / 40 : ℝ) := by
    refine hCost.trans (le_of_eq_of_le ?_ (rpow_le_rpow (by positivity) hxm
      (by norm_num : (0 : ℝ) ≤ 3 / 40)))
    rw [← rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  calc
    _ ≤ ((2 ^ (m.log2 / 20) : ℕ) : ℝ) * ((16448 * (w + 6) ^ 3 * (w + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show D + 1 ≤ 2 ^ (m.log2 / 20) * (16448 * (w + 6) ^ 3 * (w + 1)) by grind)
    _ ≤ (m : ℝ) ^ (20 : ℝ)⁻¹ * (m : ℝ) ^ (3 / 40 : ℝ) :=
      mul_le_mul (by simpa [Nat.log2_eq_log_two, one_div] using
        Nat.two_pow_log_div_le_rpow (by omega : m ≠ 0) 20) hCostLocal (by positivity)
        (by positivity)
    _ = _ := by rw [← rpow_add hmR]; norm_num

/-- `n ^ (ε / 2)` is at most a local clock `m` with `n ^ ε ≤ m + 1` once it is at least `2`. -/
private theorem rpow_half_le_localClock {ε : ℝ} {n m : ℕ} (large : 2 ≤ (n : ℝ) ^ (ε / 2))
    (hm : (n : ℝ) ^ ε ≤ m + 1) : (n : ℝ) ^ (ε / 2) ≤ m := by
  have hsq : (n : ℝ) ^ ε = ((n : ℝ) ^ (ε / 2)) ^ 2 := by
    rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  nlinarith

/-- **The private bucket at a local clock.** Fix an amplification `amplification`, `lanes` lane
bits per compressor level, a `threshold`, a multiplier `mult` and `0 < ε`. There is a depth
divisor such that, for every small enough reservation exponent `ρ` and large `n`, every local
clock `m` with `n ^ ε ≤ m + 1` and `m ≤ n` satisfies:

* `threshold ≤ m`, the depth is positive and its lanes fit the `h` lane bits;
* `amplification ^ (mult * depth)` fits in one bucket of `2 ^ low` rows;
* the depth saves the power `m ^ (1 / divisor)`;
* a port of the bucket clock has fewer than `m ^ (1 / 8)` bits;
* `BorderBucketBounds` holds at clock `m`. -/
theorem exists_borderBucketBounds (amplification lanes threshold mult : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ divisor : ℕ, 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        ∀ m : ℕ, (n : ℝ) ^ ε ≤ m + 1 → m ≤ n →
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := laneBits (2 * U) low
          let k := RowAdjacency.busWidth 115 w 0 (U - aux)
          let D := inputPortSize h low 115 k w
          threshold ≤ m ∧ 0 < depth ∧ depth * lanes ≤ h ∧ amplification ^ (mult * depth) ≤ 2 ^ low ∧
            (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ ∧ BorderBucketBounds m h low k w := by
  obtain ⟨divisor, positiveDivisor, depthBound⟩ := exists_depth_divisor (amplification ^ mult) lanes
  let p := program.map Jobs.Instruction.native
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (depthBound.and
    (eventually_ge_atTop (max threshold (355000 + 4 * p.length))))
  obtain ⟨η₁, hη₁, portCost⟩ := exists_word_cost_threshold (b := 3 * ε / 80) (by positivity)
    (cost := fun w => 16448 * (w + 6) ^ 3 * (w + 1)) (by fun_prop)
  obtain ⟨η₂, hη₂, wordCost⟩ := exists_word_cost_threshold (b := ε / 2) (by positivity)
    (cost := fun w => 2 * w + 17) (by fun_prop)
  refine ⟨divisor, positiveDivisor, min η₁ η₂, lt_min hη₁ hη₂, fun ρ hρ hη => ?_⟩
  filter_upwards [portCost ρ hρ (hη.trans_le (min_le_left ..)),
    wordCost ρ hρ (hη.trans_le (min_le_right ..)),
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 2 (M₀ : ℝ)),
    eventually_ge_atTop (2 ^ 115 : ℕ), eventually_ge_atTop (4 * p.length),
    eventually_ge_atTop (maxOperand p)] with n hPortCost hWordCost hLarge hn hProgram hOperand
  intro R w m hm hmn low depth b hb hb' aux U h k D
  have hxm := rpow_half_le_localClock ((le_max_left ..).trans hLarge) hm
  obtain ⟨⟨hDepth, hAmplification, (hLanes : depth * lanes + low ≤ m.log2), hSaving⟩, hmBig⟩ :=
    hM₀ m (by exact_mod_cast ((le_max_right ..).trans hLarge).trans hxm)
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hw, hnFit, hlLow, hClockWidth, hk, (hLog : m.log2 ≤ h + low)⟩ :=
    local_grid_bounds hb hb' aux hn (Nat.two_pow_pos _) hm1 hmn
  have hPort : ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ :=
    port_le_rpow hm1 (inputPortSize_le hClockWidth hk) hPortCost hxm
  have hWordWidth : 2 * w + 17 ≤ m := by
    exact_mod_cast (show ((2 * w + 17 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 2) from hWordCost).trans hxm
  refine ⟨(le_max_left ..).trans hmBig, hDepth, by omega, (pow_mul ..).trans_le hAmplification,
    hSaving, hPort, borderBucketBounds_of_le hw hlLow hClockWidth hk (hProgram.trans_lt hnFit)
      (hOperand.trans_lt hnFit) ((le_max_right ..).trans hmBig) ?_ hWordWidth⟩
  exact_mod_cast hPort.trans (rpow_le_self_of_one_le (by exact_mod_cast hm1) (by norm_num))

/-- The floor of `n ^ ε` is a local clock for `ε ≠ 0` and `ε ≤ 1`: `n ^ ε ≤ ⌊n ^ ε⌋₊ + 1` and
`⌊n ^ ε⌋₊ ≤ n`. The first bound needs neither hypothesis; the pair is exactly the clock
condition of `exists_borderBucketBounds`. -/
theorem floor_rpow_localClock {ε : ℝ} (hε : ε ≠ 0) (hε1 : ε ≤ 1) (n : ℕ) :
    (n : ℝ) ^ ε ≤ (⌊(n : ℝ) ^ ε⌋₊ : ℝ) + 1 ∧ ⌊(n : ℝ) ^ ε⌋₊ ≤ n := by
  refine ⟨(Nat.lt_floor_add_one _).le, Nat.floor_le_of_le ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_rpow hε]
  · exact rpow_le_self_of_one_le (by exact_mod_cast hn) hε1

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
