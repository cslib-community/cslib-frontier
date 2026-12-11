/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Meaning
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Complete charged execution of the shared native encoder

This module proves charged execution for header initialization, alternating buffer control,
final output copying, initialized `State.init` inputs, and flat halting runs of the fixed
32-register shared tensor encoders defined in `Meaning`.

The code is directly over the standard unsigned WordRAM. Its signed add/subtract blocks use
two extra target bits and respectively at most fifteen/seventeen actual instructions. There
is no whole-program signed compiler in this construction and no uncharged simulation premise.

## Main definitions

* `Encoding.addressBound`: explicit bound for the encoder's unsigned addresses and counters.
* `Encoding.destination`, `Encoding.source`: the alternating buffer addresses.
* `Encoding.Progress`: the mixed-radix array and frame invariant after a stage.
* `Encoding.timeBound`: explicit total instruction bound `240 * (L + 1) * 10 ^ L`.

## Main results

* `Encoding.exec_setup`: load the header and compute both powers, buffer addresses and
  loop parameters within `5L+18` native instructions, preserving every memory cell.
* `Encoding.exec_copyOut`: reuse the native array copy, including equal blocks and both
  possible disjoint address orders, with its charged `7n+4` bound.
* `Encoding.exec_coordinates`: all shared coordinate transforms, with charged loop control.
* `Encoding.exec`: complete initialization, transforms and fixed-output copy with an explicit
  `240 * (L+1) * 10^L` native instruction bound.
* `Encoding.exec_input`: flat signed array, concrete depth header and actual `State.init`.
* `Encoding.exec_left`, `Encoding.exec_right`: all public tensor encodings, at every depth.
* `Encoding.runs_left`, `Encoding.runs_right`: actual flat runs from `State.init`, the complete
  output memory block, preserved outside frame, and a charged final halt.
* `Encoding.program_length_le`: one finite code-size bound independent of depth and width.

## References

The encodings are from [AlmanWilliams2026, Section 2.4.1]; see `Meaning` for provenance.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DigitCodes
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open CoordinateTransform

/-! ### Charged initialization from the actual depth header -/

/-- An explicit bound for the encoder's unsigned addresses, index products and counters. -/
@[expose] def addressBound (L : ℕ) : ℕ := L + 64 + 64 * 10 ^ L

/-- Registers and memory after header initialization. This is only a postcondition; it
contains no execution, resource or intermediate-fit assumption. -/
structure SetupPost (L : ℕ) (x y : Data 32) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- Depth loaded from memory address one. -/
  depth : y.regs Encoding.depth = L
  /-- Computed input size. -/
  inputSize : y.regs Encoding.inputSize = 7 ^ L
  /-- Computed buffer capacity. -/
  capacity : y.regs Encoding.capacity = 10 ^ L
  /-- First output address. -/
  output : y.regs Encoding.output = outputBase L
  /-- First scratch address. -/
  scratch : y.regs Encoding.scratch = scratchBase L
  /-- Original input base. -/
  src : y.regs Encoding.src = 2
  /-- First destination buffer. -/
  dst : y.regs Encoding.dst = outputBase L
  /-- First source suffix length. -/
  stride : y.regs Encoding.stride = 7 ^ L
  /-- The empty transformed prefix. -/
  prefixes : y.regs Encoding.prefixes = 1
  /-- No coordinates transformed yet. -/
  stage : y.regs Encoding.stage = 0
  /-- Counter increment. -/
  one : y.regs Encoding.one = 1
  /-- Input radix. -/
  seven : y.regs Encoding.seven = 7
  /-- Output radix. -/
  ten : y.regs Encoding.ten = 10

/-- Header loads, both power computations, address arithmetic and counter initialization
are included. The only fit premise is the explicit bound on ordinary natural numbers. -/
theorem exec_setup {w : ℕ} (L : ℕ) (x : Data 32) (hheader : x.mem 1 = L)
    (haddr : Fits w (addressBound L)) :
    ∃ y, ExecWithin w setup x y (5 * L + 18) ∧ SetupPost L x y := by
  have h1 : Fits w 1 := haddr.of_le (by unfold addressBound; omega)
  have h2 : Fits w 2 := haddr.of_le (by unfold addressBound; omega)
  have h7 : Fits w 7 := haddr.of_le (by unfold addressBound; omega)
  have h10 : Fits w 10 := haddr.of_le (by unfold addressBound; omega)
  have hpow (b j : ℕ) (hb : b ≤ 10) (hj : j ≤ L) : Fits w (b ^ j) := by
    apply haddr.of_le
    have hbj := Nat.pow_le_pow_left hb j
    have hjL := Nat.pow_le_pow_right (by decide : 1 ≤ (10 : ℕ)) hj
    unfold addressBound
    omega
  let P (j : ℕ) (y : Data 32) : Prop :=
    y.mem = x.mem ∧ y.regs inputSize = 7 ^ j ∧ y.regs capacity = 10 ^ j
  have h7_10 := Nat.pow_le_pow_left (by decide : 7 ≤ 10) L
  have hout : Fits w (2 + 7 ^ L) := haddr.of_le (by rw [addressBound]; omega)
  have hscratch : Fits w (2 + 7 ^ L + 10 ^ L) := haddr.of_le (by rw [addressBound]; omega)
  unfold setup setupHead setupTail
  wram_exec [hheader, h1, h7, h10]
  wram_loop_count P limit L cost 3
  · intro j hjL v m hj ⟨hm, hi, hcap⟩
    have hpi : Fits w (7 ^ j * 7) := pow_succ 7 j ▸ hpow 7 _ (by decide) (by omega)
    have hpc : Fits w (10 ^ j * 10) := pow_succ 10 j ▸ hpow 10 _ (by decide) (by omega)
    have hjfit : Fits w (j + 1) := haddr.of_le (by rw [addressBound]; omega)
    wram_exec [powerBody, hj, hi, hcap, hpi, hpc, hjfit]
    wram_simp [hj, hm, pow_succ]
  · rintro v m - ⟨hm, hin, hcap⟩
    wram_exec [hin, hcap, h2, h1, hout, hscratch]
    constructor <;> wram_simp [outputBase, scratchBase, hm, hin, hcap]

/-- The actual flat input fits the target machine. Each signed input value uses the existing
canonical encoding; the depth and the ordinary unsigned length header are bounded separately. -/
theorem input_fits {w L : ℕ} (hw : 0 < w) (a : Fin (7 ^ L) → ℤ) (A : ℤ)
    (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) : InputFits (w + 2) (input L a) := by
  have hpow : (1 : ℤ) ≤ (7 ^ L : ℕ) := by
    exact_mod_cast Nat.one_le_pow L 7 (by decide)
  have hAfit : A < (2 : ℤ) ^ (w - 1) := by nlinarith
  refine ⟨?_, ?_⟩
  · simp only [input, List.length_cons, List.length_ofFn]
    apply haddr.of_le
    have := Nat.pow_le_pow_left (by decide : 7 ≤ 10) L
    unfold addressBound
    omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact haddr.of_le (by unfold addressBound; omega)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      have hi : GenericRAM.Signed.Fits w (a i) := by
        have h := abs_lt.mp ((ha i).trans_lt hAfit)
        exact ⟨hw, h.1.le, h.2⟩
      exact (Cslib.WordRAM.Signed.encode_fits hi).mono (by omega)

/-! ### Copying the final encoding to its fixed output block -/

/-- The final copy uses seven instructions per output word plus four instructions of setup
and loop termination. Equal source/output blocks are permitted, so odd and even depths use
the same fixed program. All other registers retain their values. -/
theorem exec_copyOut {w : ℕ} (x : Data 32) (h1 : Fits w 1)
    (hs : Fits w (x.regs src + x.regs capacity))
    (hd : Fits w (x.regs output + x.regs capacity))
    (hdisj : x.regs src + x.regs capacity ≤ x.regs output ∨
      x.regs output + x.regs capacity ≤ x.regs src ∨ x.regs src = x.regs output) :
    ∃ y, ExecWithin w copyOut x y (7 * x.regs capacity + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem (x.regs src) (x.regs output) (x.regs capacity) ∧
      (∀ i, i ≠ cell → i ≠ address → i ≠ accumulator → i ≠ one → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hm, _, _, _⟩, -⟩ := ExecWithin.rename_post copyRegisters_injective
    (ArrayCopy.exec_of_separated_or_eq (x.comap copyRegisters) h1 hs hd hdisj)
  refine ⟨y, he, hm, ?_⟩
  intro i hc ha hv ho
  apply he.regs_eq
  have hp : ∀ i : Fin 32, i ≠ cell → i ≠ address → i ≠ accumulator → i ≠ one →
      copyOut.Preserves i := by decide +kernel
  exact hp i hc ha hv ho

/-! ### Alternating buffers for the shared native encoder -/

/-- Destination of the next coordinate transform; always one of the two fixed buffers. -/
@[expose] def destination (L : ℕ) : ℕ → ℕ
  | 0 => outputBase L
  | j + 1 => if destination L j = outputBase L then scratchBase L else outputBase L

/-- Source of the next coordinate transform; initially the preserved input segment. -/
@[expose] def source (L : ℕ) : ℕ → ℕ
  | 0 => 2
  | j + 1 => destination L j

/-- A destination is either the fixed output block or the scratch block. -/
theorem destination_cases (L j : ℕ) :
    destination L j = outputBase L ∨ destination L j = scratchBase L := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j => unfold destination; split <;> simp

/-- After the initial transform, the source is also one of the two buffers. -/
theorem source_cases {L j : ℕ} (hj : 0 < j) :
    source L j = outputBase L ∨ source L j = scratchBase L := by
  cases j with
  | zero => omega
  | succ j => exact destination_cases L j

/-- The two alternating buffer addresses differ at every stage. -/
theorem source_ne_destination (L j : ℕ) : source L j ≠ destination L j := by
  have hpos : 0 < 10 ^ L := by positivity
  have h7pos : 0 < 7 ^ L := by positivity
  cases j with
  | zero => simp only [source, destination, outputBase]; omega
  | succ j =>
    rcases destination_cases L j with h | h <;>
      simp only [source, destination, scratchBase, h] <;> split_ifs <;> omega

/-- Both current addresses are bounded by the end of the second buffer. -/
theorem buffer_address_le (L j : ℕ) :
    source L j ≤ 2 + 2 * 10 ^ L ∧ destination L j ≤ 2 + 2 * 10 ^ L := by
  have h7 := Nat.pow_le_pow_left (by decide : 7 ≤ 10) L
  have hd := destination_cases L j
  have hs : source L j = 2 ∨ source L j = outputBase L ∨ source L j = scratchBase L := by
    cases j with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (destination_cases L j)
  simp only [scratchBase, outputBase] at hs hd
  constructor <;> omega

/-- Arrays stored at consecutive buffers are disjoint, in either order. The initial input
ends exactly at the first output address. -/
theorem buffers_separated {L j k N : ℕ} (hjk : j + k = L)
    (hN : N ≤ 10 ^ L) :
    source L j + 10 ^ j * 7 ^ k ≤ destination L j ∨
      destination L j + N ≤ source L j := by
  have hsize : 10 ^ j * 7 ^ k ≤ 10 ^ L := by simpa only [hjk] using stageSize_le j k
  cases j with
  | zero =>
    simp [source, destination, outputBase, ← hjk]
  | succ j =>
    have hs := source_cases (L := L) (j := j + 1) (by omega)
    have hd := destination_cases L (j + 1)
    have hne := source_ne_destination L (j + 1)
    unfold scratchBase at hs hd
    omega

/-- The shared-array invariant at depth `j`. All fields describe ordinary registers or
mathematical memory values. Execution, timing and width are proved separately. -/
structure Progress (side : Bool) (L j : ℕ) (arr : ℕ → ℤ) (initial : ℕ → ℕ)
    (y : Data 32) : Prop where
  /-- Fixed parameters retained across coordinate stages. -/
  fixed : y.regs depth = L ∧ y.regs capacity = 10 ^ L ∧
    y.regs output = outputBase L ∧ y.regs scratch = scratchBase L ∧
    y.regs one = 1 ∧ y.regs seven = 7 ∧ y.regs ten = 10
  /-- Number of transformed coordinates. -/
  stage : y.regs Encoding.stage = j
  /-- Number of transformed prefixes. -/
  prefixes : y.regs Encoding.prefixes = 10 ^ j
  /-- Original suffix length in the current source. -/
  stride : y.regs Encoding.stride = 7 ^ (L - j)
  /-- Current source address. -/
  src : y.regs Encoding.src = source L j
  /-- Current destination address. -/
  dst : y.regs Encoding.dst = destination L j
  /-- The source holds exactly the shared prefix sums. -/
  values : ∀ p < 10 ^ j, ∀ r < 7 ^ (L - j),
    y.mem (source L j + p * 7 ^ (L - j) + r) =
      encode (value (table (coefficients side)) j (L - j) arr p r)
  /-- Input, headers and all cells outside both work buffers are preserved. -/
  frame : ∀ a, ¬(outputBase L ≤ a ∧ a < scratchBase L + 10 ^ L) → y.mem a = initial a

/-- The actual header initialization establishes the zero-stage invariant from the original
flat input segment. No scratch values or preinitialized coefficient tables are required. -/
theorem progress_zero (side : Bool) (L : ℕ) (arr : ℕ → ℤ) (x y : Data 32)
    (hy : SetupPost L x y) (hinput : ∀ i < 7 ^ L, x.mem (2 + i) = encode (arr i)) :
    Progress side L 0 arr x.mem y := by
  refine ⟨⟨hy.depth, hy.capacity, hy.output, hy.scratch, hy.one, hy.seven, hy.ten⟩,
    hy.stage, hy.prefixes, by simpa only [Nat.sub_zero] using hy.stride, hy.src, hy.dst,
    fun p hp r hr => ?_, fun a _ => congrFun hy.mem a⟩
  obtain rfl : p = 0 := Nat.lt_one_iff.mp hp
  rw [hy.mem, value_zero]
  simpa only [source, Nat.sub_zero, Nat.zero_mul, Nat.add_zero] using hinput r hr

/-- One proved native stage advances the mixed-radix invariant. The signed magnitude bound
comes from the original input and the number of coordinates already transformed. -/
theorem progress_step {w L j : ℕ} (hw : 0 < w) (hj : j < L) (side : Bool)
    (arr : ℕ → ℤ) (initial : ℕ → ℕ) (x : Data 32) (hx : Progress side L j arr initial x)
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ i < 7 ^ L, |arr i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    ∃ y, ExecWithin (w + 2) (stageBody side) x y (207 * 10 ^ L + 12) ∧
      Progress side L (j + 1) arr initial y := by
  let k := L - (j + 1)
  let n := 7 ^ k
  let P := 10 ^ j
  have hn : 0 < n := by dsimp only [n]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hk : L - j = k + 1 := by omega
  have hjk : j + (k + 1) = L := by omega
  have hjk' : j + 1 + k = L := by omega
  have hstride : 7 ^ (L - j) = 7 * n := by rw [hk, pow_succ']
  have hN : 10 * P * n ≤ 10 ^ L := by
    simpa only [hjk', pow_succ', P, n] using stageSize_le (j + 1) k
  have hcoeff : ∀ t < 10, ∀ s < 7, |table (coefficients side) t s| ≤ 1 := fun t _ s _ => by
    unfold table coefficients
    cases side
    exacts [abs_phi_le_one _ _, abs_psi_le_one _ _]
  let v (i : ℕ) (a : Fin 7) : ℤ := value (table (coefficients side)) j (k + 1) arr
    (i / (10 * n)) (a.val * n + i % n)
  let B : ℤ := (7 ^ j : ℕ) * A
  have hB : 0 ≤ B := mul_nonneg (by positivity) hA
  have hsuffix (i : ℕ) (a : Fin 7) : a.val * n + i % n < 7 ^ (k + 1) := by
    have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a.isLt)
    have hr := Nat.mod_lt i hn
    rw [pow_succ']
    change a.val * n + i % n < 7 * n
    nlinarith only [hm, hr]
  have hv : ∀ i < 10 * P * n, ∀ a, |v i a| ≤ B := fun i _ a =>
    abs_value_le_of_input hcoeff hjk _ _ (hsuffix i a) ha
  have hload : ∀ i < 10 * P * n, ∀ a,
      x.mem (source L j + (i / (10 * n) * 7 + a.val) * n + i % n) = encode (v i a) := by
    intro i hi a
    have hp : i / (10 * n) < 10 ^ j :=
      Nat.div_lt_of_lt_mul (by dsimp only [P] at hi; nlinarith only [hi])
    have hidx : source L j + (i / (10 * n) * 7 + a.val) * n + i % n =
        source L j + i / (10 * n) * 7 ^ (L - j) + (a.val * n + i % n) := by
      rw [hstride]
      ring
    rw [hidx, hx.values _ hp _ (by rw [hk]; exact hsuffix i a), hk]
  have hvalue : 7 * B < (2 : ℤ) ^ (w - 1) := by
    have hpowZ : ((7 ^ (j + 1) : ℕ) : ℤ) ≤ (7 ^ L : ℕ) :=
      mod_cast Nat.pow_le_pow_right (by decide) hj
    simpa only [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_assoc, B] using
      (mul_le_mul_of_nonneg_right hpowZ hA).trans_lt hmag
  have hbound := buffer_address_le L j
  have hcap : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  have hnative : Fits (w + 2) (source L j + destination L j + 64 + 64 * P * n) :=
    haddr.of_le (by unfold addressBound; nlinarith only [hbound.1, hbound.2, hN, hcap])
  have hseparate : source L j + 7 * P * n ≤ destination L j ∨
      destination L j + 10 * P * n ≤ source L j := by
    simpa only [hstride, P, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      buffers_separated (k := L - j) (by omega : j + (L - j) = L) hN
  obtain ⟨y, he, hm, hf, hsrc, hdst, hstr, hp, hstage, hreg⟩ := exec_stageBody hw side x
    P n (source L j) (destination L j) j (outputBase L) (scratchBase L) hP hn hx.src hx.dst
    hx.stage (by simpa only [hstride] using hx.stride) hx.prefixes hx.fixed.2.2.2.2.2.1
    hx.fixed.2.2.2.2.2.2 hx.fixed.2.2.2.2.1 hx.fixed.2.2.1 hx.fixed.2.2.2.1 v B hB hv hload
    hvalue hnative (haddr.of_le (by unfold addressBound; omega)) hseparate
  refine ⟨y, he.mono (by omega), ?_⟩
  have hr (a : Fin 32) (ha : 9 ≤ a.val) (hl : ¬StageLocal a) : y.regs a = x.regs a := hreg a ha hl
  refine ⟨?_, hstage, ?_, hstr, hsrc, hdst, ?_, ?_⟩
  · regs_frame
  · simpa only [P, pow_succ'] using hp
  · intro p hpp r hrr
    have hrr' : r < n := hrr
    have hpp' : p < 10 * P := by simpa only [pow_succ', P] using hpp
    have hprod := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hpp')
    have hi : p * n + r < 10 * P * n := by nlinarith only [hprod, hrr']
    have hvout := hm (p * n + r) hi
    rw [stageResult_value side j k (p * n + r) arr, Nat.mul_add_div_of_lt p hrr',
      Nat.mul_add_mod_of_lt hrr'] at hvout
    simpa only [source, n, k, Nat.add_assoc] using hvout
  · refine fun a haout => (hf a ?_).trans (hx.frame a haout)
    rcases destination_cases L j with hd | hd <;> rw [hd] <;> unfold scratchBase at * <;> omega

/-! ### Complete charged execution of the shared encoder -/

/-- Explicit total instruction bound, including header preparation, all index arithmetic,
stage and cell loop control, and the final copy. A final halt costs one additional instruction. -/
@[expose] def timeBound (L : ℕ) : ℕ := 240 * (L + 1) * 10 ^ L

/-- Every coordinate stage is executed natively. Charging every stage at the maximum buffer
size gives `L * (207 * 10^L + 14) + 2` instructions, including both outer loop controls. -/
theorem exec_coordinates {w L : ℕ} (hw : 0 < w) (side : Bool) (arr : ℕ → ℤ)
    (initial : ℕ → ℕ) (x : Data 32) (hx : Progress side L 0 arr initial x)
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ i < 7 ^ L, |arr i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt stage depth) (stageBody side)) x y
        (L * (207 * 10 ^ L + 14) + 2) ∧ Progress side L L arr initial y := by
  wram_loop_count (fun j y => Progress side L j arr initial y)
    limit L cost (207 * 10 ^ L + 12) [hx.stage, hx.fixed.1]
  · cases side <;> decide
  · intro j hlt v m _ hy
    wram_call (progress_step hw hlt side arr initial _ hy A hA ha hmag haddr) with z hz
    exact ⟨le_rfl, hz.stage, hz⟩
  · intro v m _ hy
    exact ⟨le_rfl, hy⟩

/-- The encoder runs from a concrete flat memory layout and preserves every cell outside
its output/scratch region. Only the original input magnitude and explicit address bounds are
assumed; every intermediate signed arithmetic fit is derived in the coordinate-stage proof. -/
theorem exec {w L : ℕ} (hw : 0 < w) (side : Bool) (arr : ℕ → ℤ) (x : Data 32)
    (hheader : x.mem 1 = L) (hinput : ∀ i < 7 ^ L, x.mem (2 + i) = encode (arr i))
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ i < 7 ^ L, |arr i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    ∃ y, ExecWithin (w + 2) (program side) x y (timeBound L) ∧
      (∀ p < 10 ^ L, y.mem (outputBase L + p) =
        encode (value (table (coefficients side)) L 0 arr p 0)) ∧
      (∀ a, ¬(outputBase L ≤ a ∧ a < scratchBase L + 10 ^ L) → y.mem a = x.mem a) ∧
      y.regs output = outputBase L ∧ y.regs capacity = 10 ^ L := by
  obtain ⟨z, hz, hsetup⟩ := exec_setup L x hheader haddr
  have hzero := progress_zero side L arr x z hsetup hinput
  obtain ⟨u, hu, hp⟩ := exec_coordinates hw side arr x.mem z hzero A hA ha hmag haddr
  have hsource := hp.src
  have hout := hp.fixed.2.2.1
  have hcap := hp.fixed.2.1
  have hcap1 : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  have hsfit : Fits (w + 2) (u.regs src + u.regs capacity) := by
    have hb := (buffer_address_le L L).1
    rw [hsource, hcap]; exact haddr.of_le (by unfold addressBound; omega)
  have hdfit : Fits (w + 2) (u.regs output + u.regs capacity) := by
    have h7 := Nat.pow_le_pow_left (by decide : 7 ≤ 10) L
    rw [hout, hcap]; exact haddr.of_le (by unfold addressBound outputBase; omega)
  have hdisj : u.regs src + u.regs capacity ≤ u.regs output ∨
      u.regs output + u.regs capacity ≤ u.regs src ∨ u.regs src = u.regs output := by
    rw [hsource, hout, hcap]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · left; decide
    rcases source_cases (L := L) (j := L) (by omega) with h | h
    exacts [Or.inr (Or.inr h), Or.inr (Or.inl (by rw [h]; rfl))]
  obtain ⟨y, hy, hymem, hyr⟩ := exec_copyOut u (haddr.of_le (by unfold addressBound; omega))
    hsfit hdfit hdisj
  have hLcap : L ≤ L * 10 ^ L := Nat.le_mul_of_pos_right L hcap1
  refine ⟨y, (hz.seq (hu.seq hy)).mono
      (by rw [hcap]; unfold timeBound; nlinarith only [hcap1, hLcap]),
    fun p hpp => ?_, fun a haout => ?_, by regs_frame, by regs_frame⟩
  · rw [hymem, hsource, hout, hcap, ArrayCopy.copyPrefix_read hpp]
    simpa only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero] using
      hp.values p hpp 0 (by simp)
  · rw [hymem, hsource, hout, hcap,
      ArrayCopy.copyPrefix_outside (by unfold scratchBase at haout; omega)]
    exact hp.frame a haout

/-! ### Initialized-input and flat standard-WordRAM clients -/

private theorem getD_ofFn {N : ℕ} (f : Fin N → ℤ) (i : Fin N) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The complete native encoder starts from the ordinary `State.init` convention with a
real depth header and encoded input words. It returns all flat shared-transform values, keeps
the input and every outside cell, and leaves only target-sized words in memory and registers. -/
theorem exec_input {w L : ℕ} (hw : 0 < w) (side : Bool) (a : Fin (7 ^ L) → ℤ)
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    InputFits (w + 2) (input L a) ∧
    ∃ y, ExecWithin (w + 2) (program side) (State.init (input L a)).data y (timeBound L) ∧
      y.Bounded (w + 2) ∧
      (∀ p < 10 ^ L, y.mem (outputBase L + p) = encode
        (value (table (coefficients side)) L 0 (fun i => (List.ofFn a).getD i 0) p 0)) ∧
      (∀ b, ¬(outputBase L ≤ b ∧ b < scratchBase L + 10 ^ L) →
        y.mem b = (State.init (input L a) : State 32).data.mem b) ∧
      y.regs output = outputBase L ∧ y.regs capacity = 10 ^ L := by
  have hi := input_fits hw a A hA ha hmag haddr
  let x : Data 32 := (State.init (input L a)).data
  have hinput (i : ℕ) (hlt : i < 7 ^ L) :
      x.mem (2 + i) = encode ((List.ofFn a).getD i 0) := by
    have hidx : 2 + i = (i + 1) + 1 := by omega
    change (Data.init (input L a) : Data 32).mem (2 + i) = _
    rw [hidx, Data.init_mem_succ]
    simp only [input, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hlt)]
    simpa using congrArg encode (getD_ofFn a ⟨i, hlt⟩).symm
  obtain ⟨y, he, hv, hf, ho, hc⟩ := exec hw side (fun i => (List.ofFn a).getD i 0) x
    (by simp [x, State.init, Data.init, input]) hinput A hA
    (fun i hlt => getD_ofFn a ⟨i, hlt⟩ ▸ ha _) hmag haddr
  exact ⟨hi, y, he, he.bounded (Data.Bounded.init hi), hv, hf, ho, hc⟩

/-- Complete left encoder on arbitrary signed arrays indexed by the original seven-symbol
strings. Every one of the `10^L` leaves receives the unchanged public `encodingL` value. -/
theorem exec_left {w L : ℕ} (hw : 0 < w) (a : LeftStr L → ℤ) (A : ℤ)
    (hA : 0 ≤ A) (ha : ∀ u, |a u| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    InputFits (w + 2) (inputL a) ∧
    ∃ y, ExecWithin (w + 2) (program false) (State.init (inputL a)).data y (timeBound L) ∧
      y.Bounded (w + 2) ∧
      (∀ τ, y.mem (outputBase L + (leafIndex τ).val) = encode (encodingL a τ)) ∧
      (∀ b, ¬(outputBase L ≤ b ∧ b < scratchBase L + 10 ^ L) →
        y.mem b = (State.init (inputL a) : State 32).data.mem b) ∧
      y.regs output = outputBase L ∧ y.regs capacity = 10 ^ L := by
  let f : Fin (7 ^ L) → ℤ := fun i => a (fun ℓ => leftAt (finFunctionFinEquiv.symm i ℓ))
  obtain ⟨hi, y, he, hb, hv, hf, ho, hc⟩ := exec_input hw false f A hA (fun _ => ha _) hmag haddr
  refine ⟨hi, y, he, hb, fun τ => ?_, hf, ho, hc⟩
  have harr (u : Fin L → Fin 7) :
      (List.ofFn f).getD (finFunctionFinEquiv u).val 0 = a (fun i => leftAt (u i)) := by
    rw [getD_ofFn]
    simp only [f, Equiv.symm_apply_apply]
  simpa only [value_final_left a (fun i => (List.ofFn f).getD i 0) harr τ] using
    hv (leafIndex τ) (leafIndex τ).isLt

/-- Complete right encoder on arbitrary signed arrays with the original `encodingR` API. -/
theorem exec_right {w L : ℕ} (hw : 0 < w) (a : RightStr L → ℤ) (A : ℤ)
    (hA : 0 ≤ A) (ha : ∀ u, |a u| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    InputFits (w + 2) (inputR a) ∧
    ∃ y, ExecWithin (w + 2) (program true) (State.init (inputR a)).data y (timeBound L) ∧
      y.Bounded (w + 2) ∧
      (∀ τ, y.mem (outputBase L + (leafIndex τ).val) = encode (encodingR a τ)) ∧
      (∀ b, ¬(outputBase L ≤ b ∧ b < scratchBase L + 10 ^ L) →
        y.mem b = (State.init (inputR a) : State 32).data.mem b) ∧
      y.regs output = outputBase L ∧ y.regs capacity = 10 ^ L := by
  let f : Fin (7 ^ L) → ℤ := fun i => a (fun ℓ => rightAt (finFunctionFinEquiv.symm i ℓ))
  obtain ⟨hi, y, he, hb, hv, hf, ho, hc⟩ := exec_input hw true f A hA (fun _ => ha _) hmag haddr
  refine ⟨hi, y, he, hb, fun τ => ?_, hf, ho, hc⟩
  have harr (u : Fin L → Fin 7) :
      (List.ofFn f).getD (finFunctionFinEquiv u).val 0 = a (fun i => rightAt (u i)) := by
    rw [getD_ofFn]
    simp only [f, Equiv.symm_apply_apply]
  simpa only [value_final_right a (fun i => (List.ofFn f).getD i 0) harr τ] using
    hv (leafIndex τ) (leafIndex τ).isLt

/-- A single code-size bound for both fixed encoders, including the final halt. -/
theorem program_length_le (side : Bool) : ((program side).program output).length ≤ 4096 := by
  simp only [Code.program, List.length_append, Code.length_assemble, List.length_singleton]
  cases side <;> decide +kernel

/-- Every one of the `10^L` flat output cells corresponds to exactly one original leaf. -/
theorem leafIndex_bijective (L : ℕ) : Function.Bijective (leafIndex (L := L)) := by
  have h : Function.Bijective (fun τ : Leaf L => fun i => termDigits.symm (τ i)) :=
    (Equiv.piCongrRight fun _ : Fin L => termDigits.symm).bijective
  change Function.Bijective (fun τ : Leaf L =>
    finFunctionFinEquiv (fun i => termDigits.symm (τ i)))
  exact finFunctionFinEquiv.bijective.comp h

/-- Actual flat native left-encoding execution. The prefix exposes every output memory cell;
the same run then halts at its fixed final instruction, charging one more instruction. -/
theorem runs_left {w L : ℕ} (hw : 0 < w) (a : LeftStr L → ℤ) (A : ℤ)
    (hA : 0 ≤ A) (ha : ∀ u, |a u| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    InputFits (w + 2) (inputL a) ∧
    ∃ y n, n ≤ timeBound L ∧
      Runs (w + 2) ((program false).program output) (State.init (inputL a))
        ⟨(program false).size, y⟩ n ∧
      Executes (w + 2) ((program false).program output) (State.init (inputL a))
        (outputBase L) (n + 1) ∧
      (∀ τ, y.mem (outputBase L + (leafIndex τ).val) = encode (encodingL a τ)) ∧
      (∀ b, ¬(outputBase L ≤ b ∧ b < scratchBase L + 10 ^ L) →
        y.mem b = (State.init (inputL a) : State 32).data.mem b) := by
  obtain ⟨hi, y, ⟨n, hn, he⟩, _, hv, hf, ho, _⟩ := exec_left hw a A hA ha hmag haddr
  refine ⟨hi, y, n, hn, ?_, ?_, hv, hf⟩
  · simpa only [Nat.zero_add, State.init] using he.runs (pc := 0)
      (p := (program false).program output) (Program.Contains.self _).append_left
  · simpa only [ho, State.init] using he.executes output

/-- Actual flat native right-encoding execution, with all output cells and the same charged
standard-WordRAM calling convention and final halt. -/
theorem runs_right {w L : ℕ} (hw : 0 < w) (a : RightStr L → ℤ) (A : ℤ)
    (hA : 0 ≤ A) (ha : ∀ u, |a u| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    InputFits (w + 2) (inputR a) ∧
    ∃ y n, n ≤ timeBound L ∧
      Runs (w + 2) ((program true).program output) (State.init (inputR a))
        ⟨(program true).size, y⟩ n ∧
      Executes (w + 2) ((program true).program output) (State.init (inputR a))
        (outputBase L) (n + 1) ∧
      (∀ τ, y.mem (outputBase L + (leafIndex τ).val) = encode (encodingR a τ)) ∧
      (∀ b, ¬(outputBase L ≤ b ∧ b < scratchBase L + 10 ^ L) →
        y.mem b = (State.init (inputR a) : State 32).data.mem b) := by
  obtain ⟨hi, y, ⟨n, hn, he⟩, _, hv, hf, ho, _⟩ := exec_right hw a A hA ha hmag haddr
  refine ⟨hi, y, n, hn, ?_, ?_, hv, hf⟩
  · simpa only [Nat.zero_add, State.init] using he.runs (pc := 0)
      (p := (program true).program output) (Program.Contains.self _).append_left
  · simpa only [ho, State.init] using he.executes output

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding
