/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowLane
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLaneWriter
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowBounds
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowRangeSums

/-!
# The cost of the window records of the diagonal verifier

The diagonal verifier copies the window record `freeWindowForLane` of each lane into the jobs
it gathers. For each entry of a lane, the directory gather is charged `diagonalWindowCost`: the
steps `WriteLocalJobLane.seedTicks` of writing the entry and 17 steps per bit of the entry in the
encoded lane.

`DiagonalWindowSizes` bounds the bits of a window record: its numbers have at most `wc + 1` bits
and it has at most `rV + 2` initial registers. `DiagonalWindowRoom` adds lengths linear in the
`2 ^ low` literals of a lane for its slices and query words, and `diagonal_window_bounds` proves
it for the record of every lane. Under the bit bounds, `diagonal_window_cost_le` bounds the charge
of one record by `(wc + 1) * (2968 * (wc + 1) + 562 * G + 149 * Q)`, for `G` advice rows and `Q`
query words. Over the `2 ^ h` lanes, `WindowConfig.sum_ranges_lenL_le`,
`WindowConfig.sum_ranges_lenG_le` and `WindowConfig.sum_ranges_qLen_le` bound the link rows by
`L + 4 * 2 ^ h`, the gate rows by `n * L + 2 * 2 ^ h` and the query words by `qSpan`, for advice
of length `L` and `qSpan` query literals. So `diagonal_all_windows_le` charges all window records
at most `(wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * L + 149 * qSpan)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalWindowCost`: the charge of the
  directory gather for one entry of a lane.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalWindowSizes`: the bit bounds of a
  window record.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalWindowRoom`: the bit and length
  bounds of a window record.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_window_bounds`: the window record
  of every lane has the room `DiagonalWindowRoom`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_window_cost_le`: the charge of one
  window record is linear in the advice rows and query words it reads.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_all_windows_le`: the charge of the
  window records of all lanes.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords

/-- The charge of the directory gather for one entry `ow` of a lane: the steps
`WriteLocalJobLane.seedTicks` of writing it, for `d` sorter rows and a shared prefix of `pref`
bits, and 17 steps per bit of the entry in the encoded lane, which has one bit for an empty entry
and `2 * (eFreeWindowParamsBin win).length + 3` bits for a window record `win`. -/
@[expose] def diagonalWindowCost (d pref : ℕ) (ow : Option FreeWindowParams) : ℕ :=
  WriteLocalJobLane.seedTicks d pref ow +
    match ow with
    | none => 17
    | some win => 34 * (eFreeWindowParamsBin win).length + 51

/-- The bit bounds of a window record `x` for `rV` registers and words of `wc` bits: `x.w` and
`x.wc` are at most `wc`, every number of `x` has at most `wc + 1` bits, and the initial registers
number at most `rV + 2`. -/
structure DiagonalWindowSizes (rV wc : ℕ) (x : FreeWindowParams) : Prop where
  /-- The word width `x.w` is at most `wc`. -/
  w_le : x.w ≤ wc
  /-- The lane word width `x.wc` is at most `wc`. -/
  wc_le : x.wc ≤ wc
  /-- `x.n` has at most `wc + 1` bits. -/
  n_size : x.n.size ≤ wc + 1
  /-- The clock `x.t` has at most `wc + 1` bits. -/
  t_size : x.t.size ≤ wc + 1
  /-- The program counter `x.pc` has at most `wc + 1` bits. -/
  pc_size : x.pc.size ≤ wc + 1
  /-- The advice length `x.adviceLen` has at most `wc + 1` bits. -/
  adviceLen_size : x.adviceLen.size ≤ wc + 1
  /-- The processor count `x.R` has at most `wc + 1` bits. -/
  R_size : x.R.size ≤ wc + 1
  /-- The size parameter `x.sz` has at most `wc + 1` bits. -/
  sz_size : x.sz.size ≤ wc + 1
  /-- The first literal `x.first` of the window has at most `wc + 1` bits. -/
  first_size : x.first.size ≤ wc + 1
  /-- The literal count `x.count` of the window has at most `wc + 1` bits. -/
  count_size : x.count.size ≤ wc + 1
  /-- The first row `x.baseL` of the link slice has at most `wc + 1` bits. -/
  baseL_size : x.baseL.size ≤ wc + 1
  /-- The first row `x.baseG` of the gate slice has at most `wc + 1` bits. -/
  baseG_size : x.baseG.size ≤ wc + 1
  /-- There are at most `rV + 2` initial registers. -/
  origStartRow_length : x.origStartRow.length ≤ rV + 2
  /-- Every initial register has at most `wc + 1` bits. -/
  origStartRow_size : ∀ z ∈ x.origStartRow, z.size ≤ wc + 1
  /-- Every address of the link slice has at most `wc + 1` bits. -/
  addrsL_size : ∀ z ∈ x.addrsL, z.size ≤ wc + 1
  /-- Every value of the link slice has at most `wc + 1` bits. -/
  valsL_size : ∀ z ∈ x.valsL, z.size ≤ wc + 1
  /-- Every address of the gate slice has at most `wc + 1` bits. -/
  addrsG_size : ∀ z ∈ x.addrsG, z.size ≤ wc + 1
  /-- Every value of the gate slice has at most `wc + 1` bits. -/
  valsG_size : ∀ z ∈ x.valsG, z.size ≤ wc + 1
  /-- Every query word has at most `wc + 1` bits. -/
  querySlice_size : ∀ z ∈ x.querySlice, z.size ≤ wc + 1

/-- The room of a window record `x` for `rV` registers, words of `wc` bits and lanes of
`2 ^ low` literals: the bit bounds `DiagonalWindowSizes rV wc x`, at most `2 ^ low / 4 + 8`
addresses and values in the link slice, at most `2 * 2 ^ low + 4` in the gate slice, and at most
`2 ^ low` query words. -/
structure DiagonalWindowRoom (rV wc low : ℕ) (x : FreeWindowParams) : Prop
    extends DiagonalWindowSizes rV wc x where
  /-- The link slice has at most `2 ^ low / 4 + 8` addresses. -/
  addrsL_length : x.addrsL.length ≤ 2 ^ low / 4 + 8
  /-- The link slice has at most `2 ^ low / 4 + 8` values. -/
  valsL_length : x.valsL.length ≤ 2 ^ low / 4 + 8
  /-- The gate slice has at most `2 * 2 ^ low + 4` addresses. -/
  addrsG_length : x.addrsG.length ≤ 2 * 2 ^ low + 4
  /-- The gate slice has at most `2 * 2 ^ low + 4` values. -/
  valsG_length : x.valsG.length ≤ 2 * 2 ^ low + 4
  /-- There are at most `2 ^ low` query words. -/
  querySlice_length : x.querySlice.length ≤ 2 ^ low

private theorem slice_size_le {α : Type*} (l : List α) (f : α → ℕ) (start count B : ℕ)
    (hf : ∀ a, f a < 2 ^ B) :
    ∀ z ∈ ((l.map f).drop start).take count, z.size ≤ B := by
  intro z hz
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  exact Nat.size_le.mpr (hf a)

section Lane

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)

/-- **The room of a window record.** If `w + 1 ≤ wc`, the numbers `n`, `t`, `pc`, `R`, `sz`,
`mLit`, the advice length, the initial registers and the query values fit `wc + 1` bits, and
there are at most `rV + 2` initial registers, then the window record of every lane `ℓ` has the
room `DiagonalWindowRoom rV wc low`. -/
theorem diagonal_window_bounds (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen R wc sz h low clock
      mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ) (hw : w + 1 ≤ wc)
    (hn : Fits (wc + 1) n) (ht : Fits (wc + 1) t) (hpc : Fits (wc + 1) pc)
    (ha : Fits (wc + 1) adviceV.length) (hR : Fits (wc + 1) R) (hsz : Fits (wc + 1) sz)
    (hm : Fits (wc + 1) mLit) (hrow : origStartRow.length ≤ rV + 2)
    (hrowFits : ∀ z ∈ origStartRow, Fits (wc + 1) z) (hν : ∀ a, Fits (wc + 1) (ν a)) :
    DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz h low clock mLit ν ℓ) := by
  let x := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
    headLen R wc sz h low clock mLit ν ℓ
  have size {z : ℕ} (hz : Fits (wc + 1) z) : z.size ≤ wc + 1 := Nat.size_le.mpr hz
  have hc : x.count ≤ 2 ^ low := LiteralSlices.count_le ..
  obtain ⟨hLb, hGb⟩ := windowRanges_len_le emit addr sel cmp family alu w n t p pc dst
    adviceV.length (R * (2 * n - 1) * 6) n headLen x.first x.count
  replace hLb := hLb.trans (Nat.add_le_add_right (Nat.div_le_div_right hc) 8)
  replace hGb := hGb.trans (by omega : 2 * x.count + 4 ≤ 2 * 2 ^ low + 4)
  have hS1 (a b) := slice_size_le adviceV (·.1.val) a b (wc + 1) fun q =>
    q.1.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hS2 (a b) := slice_size_le adviceV (·.2.val) a b (wc + 1) fun q =>
    q.2.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbL : x.baseL ≤ adviceV.length := by
    simp only [x, freeWindowForLane, windowLinkRange, adviceLinkSliceRange, adviceSliceRange]
    exact min_le_left _ _
  have hbG : x.baseG ≤ adviceV.length := by
    simp only [x, freeWindowForLane, windowGateRange, adviceGateSliceRange, adviceSliceRange]
    exact min_le_left _ _
  refine ⟨⟨(by omega : w ≤ wc), le_rfl, size hn, size ht, size hpc, size ha, size hR, size hsz,
    size (hm.of_le (min_le_left _ _)), size (hm.of_le ((Nat.sub_le ..).trans (min_le_left _ _))),
    size (ha.of_le hbL), size (ha.of_le hbG), hrow, fun z hz => size (hrowFits z hz),
    hS1 _ _, hS2 _ _, hS1 _ _, hS2 _ _, fun z hz => ?_⟩,
    (List.length_take_le ..).trans hLb, (List.length_take_le ..).trans hLb,
    (List.length_take_le ..).trans hGb, (List.length_take_le ..).trans hGb,
    (by simp only [x, freeWindowForLane, List.length_map, List.length_range]; omega : _ ≤ _).trans
      hc⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
  dsimp only
  split
  · exact size (hν _)
  · exact Nat.size_zero.trans_le (Nat.zero_le _)

end Lane

/-- **The charge of one window record.** If `x` has the bit bounds `DiagonalWindowSizes rV wc x`,
`rV ≤ wc`, there are at most `wc + 1` sorter rows `d`, the prefix length `pref` is at most that of
`x`, and each slice of `x` has at most as many values as addresses, then the gather charges at
most `(wc + 1) * (2968 * (wc + 1) + 562 * G + 149 * Q)` for `x`, where `G` counts the addresses of
both slices and `Q` the query words. -/
theorem diagonal_window_cost_le {rV wc d pref : ℕ} {x : FreeWindowParams}
    (h : DiagonalWindowSizes rV wc x) (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hf : pref ≤ (freeWindowConstPrefix x.w x.n x.t x.pc x.origStartRow x.adviceLen x.R x.sz
      x.wc).length)
    (hvl : x.valsL.length ≤ x.addrsL.length) (hvg : x.valsG.length ≤ x.addrsG.length) :
    diagonalWindowCost d pref (some x) ≤ (wc + 1) * (2968 * (wc + 1) +
      562 * (x.addrsL.length + x.addrsG.length) + 149 * x.querySlice.length) := by
  have b {z : ℕ} (hz : z.size ≤ wc + 1) : z.bits.length ≤ wc + 1 := Nat.size_eq_bits_len z ▸ hz
  have hlen : (x.addrsL ++ x.valsL ++ x.addrsG ++ x.valsG).length ≤
      2 * (x.addrsL.length + x.addrsG.length) := by
    simp only [List.length_append]
    omega
  have hbits : ∀ z ∈ x.addrsL ++ x.valsL ++ x.addrsG ++ x.valsG, z.bits.length ≤ wc + 1 := by
    simp only [List.mem_append]
    rintro z (((hz | hz) | hz) | hz)
    exacts [b (h.addrsL_size z hz), b (h.valsL_size z hz), b (h.addrsG_size z hz),
      b (h.valsG_size z hz)]
  have hq (z) (hz : z ∈ x.querySlice) := b (h.querySlice_size z hz)
  have hp := freeWindowConstPrefix_length_le x.w x.n x.t x.pc x.origStartRow x.adviceLen x.R x.sz
    x.wc (wc + 1) (b h.n_size) (b h.t_size) (b h.pc_size) (b h.adviceLen_size) (b h.R_size)
    (b h.sz_size) fun z hz => b (h.origStartRow_size z hz)
  have hb := eFreeWindowParamsBin_length_le x le_rfl (b h.first_size) (b h.count_size)
    (b h.baseL_size) (b h.baseG_size) hlen hbits le_rfl hq
  have hticks := writeFreeWindow_ticks_le d pref x (b h.first_size) (b h.count_size)
    (b h.baseL_size) (b h.baseG_size) hlen hbits le_rfl hq
  have hrow := Nat.mul_le_mul_right (4 * (wc + 1) + 2)
    (h.origStartRow_length.trans (Nat.add_le_add_right hr 2))
  have hp' : (freeWindowConstPrefix x.w x.n x.t x.pc x.origStartRow x.adviceLen x.R x.sz
      x.wc).length ≤ 4 * wc ^ 2 + 30 * wc + 33 := by
    nlinarith only [hp, hrow, h.w_le, h.wc_le]
  have hLG : (368 * (wc + 1) + 194) * (x.addrsL.length + x.addrsG.length) ≤
      (wc + 1) * 562 * (x.addrsL.length + x.addrsG.length) :=
    Nat.mul_le_mul_right _ (by omega)
  have hQ : (94 * (wc + 1) + 55) * x.querySlice.length ≤ (wc + 1) * 149 * x.querySlice.length :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [diagonalWindowCost, WriteLocalJobLane.seedTicks]
  nlinarith only [hb, hticks, hf, hp', hd, hLG, hQ]

/-- The event circuitry of a nonempty status bus has a gate: on the all-true input its status is
nonzero, so its first output, the write tag of the reserved read, is false, which no input wire
of the all-true input can be. -/
private theorem one_le_size_circuitry (emit : EventOutput.Family) {w k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (emit.circuitry w k).size := by
  let st : BitString k := fun _ => true
  let packet : BitString (OutputBuses.packetWidth w) := fun _ => true
  have hst : (BitString.equivFin k st).val ≠ 0 := fun h0 => by
    simpa [h0, st] using BitString.testBit_equivFin st ⟨0, hk⟩
  have hOut : 0 < EventOutput.outputWidth w := Nat.succ_pos _
  have inactive : (emit.circuitry w k).eval Circuits.Boolean.interpretation
      (Fin.append st packet) ⟨0, hOut⟩ = false := by
    have h := congrArg (·[0]?) (EventOutput.eval_family emit st packet)
    simpa [List.getElem?_ofFn, hOut, EventOutput.format, hst, EventOutput.encoded] using h
  cases h : (emit.circuitry w k).outputs ⟨0, hOut⟩ with
  | input j =>
    have hj : Fin.append st packet j = true :=
      Fin.addCases (fun _ => by simp [st]) (fun _ => by simp [packet]) j
    rw [Circuits.Circuit.eval, Function.comp_apply, h, Circuits.Program.trace_input,
      hj] at inactive
    exact Bool.noConfusion inactive
  | gate g => exact Nat.zero_lt_of_lt g.isLt

/-- The gate offset of `freeWindowConfig` is at least the clock `t`: the event circuitry of the
public clock has an event row of at least one gate per tick. -/
private theorem t_le_gOff (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)
    (headLen adviceLen R sz hLanes low clock mLit
      winConstPtr winConstLen argTblPtr gateTblPtr mBase : ℕ) :
    t ≤ (freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen adviceLen R sz hLanes
      low clock mLit winConstPtr winConstLen argTblPtr gateTblPtr mBase).gOff := by
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  change t ≤ D0.cache.size (augmentedDagAdviceSubIdx t p - 3) + 2
  have clock := augmentedDagSlice_realizes_clock emit addr sel cmp family alu w n t p pc dst
    adviceLen 0 [] []
  have hsize : D0.cache.size (augmentedDagAdviceSubIdx t p - 3) =
      (EventOutput.circuitry emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth rV (w + 1) pc t) t (PublicBuses.word_le_busWidth rV (w + 1) pc t)
          p).size := by
    rw [(Circuits.Boolean.Dag.cache_valid _ _).1, clock.code]
    simp only [Circuits.Circuit.code, Circuits.Program.code_eq_ofFn_lines, List.length_ofFn]
  rw [hsize]
  simp only [EventOutput.circuitry, EventOutput.bindEvents, EventOutput.emitRow,
    Circuits.Circuit.size_comp, Circuits.Circuit.size_append, Circuits.Circuit.size_replicate]
  have hEmit := one_le_size_circuitry emit (w := w + 1)
    ((Nat.succ_pos w).trans_le (PublicBuses.word_le_busWidth rV (w + 1) pc t))
  have := Nat.le_mul_of_pos_right t (show 0 <
    (Circuits.Circuit.wiring Circuits.Boolean.signature
      (EventOutput.emitterPins rV (w + 1) (RowAdjacency.busWidth rV (w + 1) pc t))).size +
      (emit.circuitry (w + 1) (RowAdjacency.busWidth rV (w + 1) pc t)).size by omega)
  omega

section Lanes

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)

/-- **The charge of all window records.** If the window record of every lane has the bit bounds
`DiagonalWindowSizes rV wc`, `2 ^ low ≤ t`, `rV ≤ wc`, there are at most `wc + 1` sorter rows `d`,
and the prefix length `pref` is at most that of the records, then the gather charges at most
`(wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * L + 149 * qSpan)` for the window
records of all `2 ^ h` lanes, for advice of length `L` and `qSpan = counterSpan (n * 2) sz n` query
literals. -/
theorem diagonal_all_windows_le (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen R wc sz h low clock
      mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) {d pref : ℕ}
    (hlow : 2 ^ low ≤ t) (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hf : pref ≤ (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length)
    (hwin : ∀ ℓ, DiagonalWindowSizes rV wc
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz h low clock mLit ν ℓ)) :
    ∑ ℓ : Fin (2 ^ h), diagonalWindowCost d pref (some (freeWindowForLane emit addr sel cmp
        family alu w n t p pc dst origStartRow adviceV headLen R wc sz h low clock mLit ν ℓ)) ≤
      (wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * adviceV.length +
        149 * counterSpan (n * 2) sz n) := by
  let win := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
    headLen R wc sz h low clock mLit ν
  let cfg := freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen adviceV.length
    R sz h low clock mLit 0 0 0 0 0
  let argTbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length
  let gateTbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length
  let res (ℓ : ℕ) := cfg.ranges argTbl gateTbl ℓ
  have lane (ℓ : ℕ) : (win ℓ).addrsL.length + (win ℓ).addrsG.length ≤ (res ℓ).lenL + (res ℓ).lenG ∧
      (win ℓ).querySlice.length ≤ (res ℓ).qLen := by
    rcases Nat.eq_zero_or_pos adviceV.length with hnil | hpos
    · rw [List.length_eq_zero_iff] at hnil
      subst hnil
      simp only [win, freeWindowForLane, List.map_nil, List.drop_nil, List.take_nil,
        List.length_nil, List.length_map, List.length_range, zero_add]
      exact ⟨Nat.zero_le _, le_rfl⟩
    · obtain ⟨-, -, -, hL, -, hG, hQ, -⟩ := ranges_eq_freeWindowForLane emit addr sel cmp
        family alu w n t p pc dst origStartRow adviceV headLen R wc sz h low clock mLit ν ℓ
        0 0 0 0 0 (by have := Nat.one_le_two_pow (n := low); omega)
      exact ⟨(congrArg₂ _ hL hG).le, hQ.le⟩
  have hcost (ℓ : ℕ) : diagonalWindowCost d pref (some (win ℓ)) ≤ (wc + 1) *
      (2968 * (wc + 1) + 562 * ((res ℓ).lenL + (res ℓ).lenG) + 149 * (res ℓ).qLen) := by
    have hv : (win ℓ).valsL.length ≤ (win ℓ).addrsL.length ∧
        (win ℓ).valsG.length ≤ (win ℓ).addrsG.length := by
      simp only [win, freeWindowForLane, List.length_take, List.length_drop, List.length_map,
        le_refl, and_self]
    refine (diagonal_window_cost_le (hwin ℓ) hr hd hf hv.1 hv.2).trans
      (Nat.mul_le_mul_left _ ?_)
    obtain ⟨h1, h2⟩ := lane ℓ
    dsimp only [win] at h1 h2
    omega
  have hg : cfg.twoLow ≤ cfg.gOff :=
    hlow.trans (t_le_gOff emit addr sel cmp family alu w n t p pc dst headLen adviceV.length R sz
      h low clock mLit 0 0 0 0 0)
  have hL := cfg.sum_ranges_lenL_le argTbl gateTbl (2 ^ h)
  have hG := cfg.sum_ranges_lenG_le argTbl gateTbl (2 ^ h) hg
  have hQ := cfg.sum_ranges_qLen_le argTbl gateTbl (2 ^ h)
  refine (Finset.sum_le_sum fun ℓ _ => hcost ℓ.val).trans ?_
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  change _ ≤ adviceV.length + 4 * 2 ^ h at hL
  change _ ≤ n * adviceV.length + 2 * 2 ^ h at hG
  change _ ≤ counterSpan (n * 2) sz n at hQ
  dsimp only [res]
  nlinarith only [hL, hG, hQ]

end Lanes

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
