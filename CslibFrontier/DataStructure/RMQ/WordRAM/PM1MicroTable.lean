/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.DataStructure.RMQ.PM1FourRussians

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Register Layout, `±1` RMQ Index Memory, and Micro-Table Preprocessing

This module defines the 28-register Word-RAM layout (`Reg`) over `Cslib.WordRAM.Basis.standard`,
the batch `±1` RMQ input/output encodings (`PM1RMQInput`, `encodePM1Input`, `pm1BatchAnswers`),
the memory and register invariants (`PM1IndexMem`, `PM1Regs`, `pm1IndexSpace`), and the first
half of linear-time `±1` RMQ preprocessing (`pm1MicroPreprocCode`): computing block parameters,
padding the depth array, filling the floor-`log₂` table, and building the Four-Russians
micro-block lookup table.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.Reg.zero`, `Reg.out`, `Reg.w0`: named
  register layout on `Fin 28` (`Reg` namespace).
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.decodeAnswers`, `decodeAnswer`: output
  answer decoders.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1RMQInput`, `encodePM1Input`,
  `pm1BatchAnswers`: canonical batch `±1` RMQ input/output specification.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1IndexMem`, `pm1IndexSpace`, `pm1StBase`,
  `PM1Regs`: memory layout and register invariants for the Farach-Colton–Bender `±1` RMQ index.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1MicroPreprocCode`: `O(m)` Word-RAM
  preprocessing for block parameters, padded depth copy, `log₂` table, and micro-block table.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1IndexSpace_le`: linear workspace
  bound `pm1IndexSpace m ≤ 10 * m + 1`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1MicroPreprocCode_spec`: `83 * m + 43`
  instruction execution certificate for the first four preprocessing phases.

## Implementation notes

* All Word-RAM modules in this hierarchy share the same 28-register ABI (`0..17` persistent
  constants, base pointers, and metadata; `18..27` scratch/argument registers `w0..w9`).
* Shared arithmetic bounds (`microIdx_lt`, `microEntry_lt`, `macroTable_lt_paddedLen`,
  `pm1StBase_add_table_eq`), pair-tape readback (`getD_flatMap_pair`), and register-frame
  helpers (`init_mem_of_pos`, `regs_set_of_lt18`, `regs_set_of_ge15`, `PM1Regs.of_eq_lt12`)
  are factored here to eliminate duplicated inline arithmetic across preprocessing, query, LCA,
  and RMQ proofs.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Cslib.DataStructure.RMQ

/-! ### Register layout (`Fin 28`) -/

namespace Reg

/-- Constant `0`. -/
abbrev zero : Fin 28 := 0
/-- Constant `1`. -/
abbrev one : Fin 28 := 1
/-- Constant `2`. -/
abbrev two : Fin 28 := 2
/-- Length `m` of the `±1` array (`m ≥ 1`). -/
abbrev mLen : Fin 28 := 3
/-- Micro-block size `b = blockSize m`. -/
abbrev blkSize : Fin 28 := 4
/-- Squared block size `b * b`. -/
abbrev blkSq : Fin 28 := 5
/-- Number of blocks `numBlocks m`. -/
abbrev numBlk : Fin 28 := 6
/-- Base address of the padded `±1` depth array `padD[0 .. paddedLen m - 1]`. -/
abbrev padBase : Fin 28 := 7
/-- Base address of the precomputed floor-log₂ table `log2Tab[0 .. numBlocks m]`. -/
abbrev logBase : Fin 28 := 8
/-- Base address of the Four-Russians micro-block table `microTab`. -/
abbrev microBase : Fin 28 := 9
/-- Base address of the block type masks `blockType[0 .. numBlocks m - 1]`. -/
abbrev typeBase : Fin 28 := 10
/-- Base address of the macro sparse table `st[0 .. (maxLog m + 1) * numBlocks m - 1]`. -/
abbrev stBase : Fin 28 := 11
/-- Number of vertices / array elements `n` in LCA and general RMQ programs. -/
abbrev nVerts : Fin 28 := 12
/-- Base address of the Euler tour array `tour[0 .. 2n - 2]`. -/
abbrev tourBase : Fin 28 := 13
/-- Base address of the first-occurrence array `firstOcc[0 .. n - 1]`. -/
abbrev firstBase : Fin 28 := 14
/-- Base address of the query-pair array `queries[0 .. 2q - 1]`. -/
abbrev qBase : Fin 28 := 15
/-- Number of queries `q`. -/
abbrev qCount : Fin 28 := 16
/-- Address of the length-prefixed output list returned by `halt out`. -/
abbrev out : Fin 28 := 17
/-- Working / argument register `w0`. -/
abbrev w0 : Fin 28 := 18
/-- Working / argument register `w1`. -/
abbrev w1 : Fin 28 := 19
/-- Working / return-value register `w2`. -/
abbrev w2 : Fin 28 := 20
/-- Scratch register `w3`. -/
abbrev w3 : Fin 28 := 21
/-- Scratch register `w4`. -/
abbrev w4 : Fin 28 := 22
/-- Scratch register `w5`. -/
abbrev w5 : Fin 28 := 23
/-- Scratch register `w6`. -/
abbrev w6 : Fin 28 := 24
/-- Scratch register `w7`. -/
abbrev w7 : Fin 28 := 25
/-- Scratch register `w8`. -/
abbrev w8 : Fin 28 := 26
/-- Scratch register `w9`. -/
abbrev w9 : Fin 28 := 27

end Reg

open Reg

/-! ### Shared I/O, Bounds, and Register-Frame Helpers -/

/-- Output decoder for batch RMQ / LCA answers: returns the decoded answer list unchanged. -/
@[expose] def decodeAnswers (out : List ℕ) : List ℕ := out

/-- Output decoder for the `i`-th answer in a returned answer list. -/
@[expose] def decodeAnswer (out : List ℕ) (i : ℕ) : Option ℕ := out[i]?

/-- Linearized micro-table index `(mk * b + i) * b + j` stays strictly below `nm * (b * b)`. -/
theorem microIdx_lt {mk nm b i j : ℕ} (hmk : mk < nm) (hi : i < b) (hj : j < b) :
    (mk * b + i) * b + j < nm * (b * b) := by
  have h1 : (mk * b + i) * b + b = (mk * b + (i + 1)) * b := by ring
  have h2 : (mk * b + (i + 1)) * b ≤ (mk * b + b) * b := Nat.mul_le_mul_right _ (by omega)
  have h3 : (mk * b + b) * b = (mk + 1) * (b * b) := by ring
  have h4 : (mk + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Every `microEntry b mask i j` with `i ≤ j < b` is strictly less than `b`. -/
theorem microEntry_lt {b mask i j : ℕ} (hij : i ≤ j) (hj : j < b) :
    microEntry b mask i j < b :=
  lt_of_le_of_lt (isRMQ_rmqArgmin (relDepth b mask) hij).le_right hj

/-- Every valid macro sparse-table entry lies strictly below `paddedLen m`. -/
theorem macroTable_lt_paddedLen {D : ℕ → ℕ} {m k i : ℕ} (hm : 1 ≤ m) (hpm1 : IsPM1 D m)
    (hi : i + 2 ^ k ≤ numBlocks m) :
    macroTable (padDepth D m) m k i < paddedLen m := by
  have hrmq := isRMQ_macroTable (isPM1_padDepth hm hpm1 (paddedLen m)) k i hi
  have h1 : (i + 2 ^ k) * blockSize m ≤ numBlocks m * blockSize m :=
    Nat.mul_le_mul_right _ hi
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2 : 1 ≤ (i + 2 ^ k) * blockSize m :=
    Nat.mul_pos (by omega) (blockSize_pos m)
  have hle := hrmq.le_right
  unfold paddedLen
  omega

/-- Positive-address readback from `Data.init xs`. -/
theorem init_mem_of_pos {k : ℕ} (xs : List ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (Data.init xs : Data k).mem a = xs.getD (a - 1) 0 := by
  cases a with
  | zero => omega
  | succ n => exact Data.init_mem_succ xs n

/-- Readback of paired query encodings `qs.flatMap fun p => [f p, g p]` at indices `2 * j` and
`2 * j + 1`. -/
theorem getD_flatMap_pair {α : Type*} (f g : α → ℕ) (qs : List α) {j : ℕ} (hj : j < qs.length) :
    (qs.flatMap fun p => [f p, g p]).getD (2 * j) 0 = f qs[j] ∧
    (qs.flatMap fun p => [f p, g p]).getD (2 * j + 1) 0 = g qs[j] := by
  induction qs generalizing j with
  | nil => simp at hj
  | cons p qs ih =>
    cases j with
    | zero => simp
    | succ j => simpa [Nat.mul_add, Nat.add_assoc] using ih (by simpa using hj)

/-- Any persistent register (`r.val < 18`) is distinct from any working register (`18 ≤ s.val`). -/
private theorem reg_ne_work {r s : Fin 28} (hr : r.val < 18) (hs : 18 ≤ s.val) : r ≠ s := by
  intro h
  subst h
  omega

/-- Setting a working register (`18 ≤ s.val`) preserves every persistent register (`r.val < 18`).
-/
theorem regs_set_of_lt18 {d : Data 28} {r s : Fin 28} {v : ℕ}
    (hr : r.val < 18) (hs : 18 ≤ s.val) : (d.set s v).regs r = d.regs r :=
  Data.set_regs_of_ne (reg_ne_work hr hs) v

/-- Setting any register below index `15` preserves registers with index `≥ 15`. -/
theorem regs_set_of_ge15 {d : Data 28} {r s : Fin 28} {v : ℕ}
    (hr : 15 ≤ r.val) (hs : s.val < 15) : (d.set s v).regs r = d.regs r := by
  refine Data.set_regs_of_ne ?_ v
  intro h
  subst h
  omega

/-- Batch `±1` RMQ input instance: a `±1` array `depth` of length `len ≥ 1` and a list of valid
closed range queries `(l, r)`. -/
structure PM1RMQInput where
  /-- Length of the `±1` array (`len ≥ 1`). -/
  len : ℕ
  /-- Positivity of `len`. -/
  len_pos : 0 < len
  /-- Entries of the `±1` array. -/
  depth : Fin len → ℕ
  /-- Adjacent entries differ by exactly `1`. -/
  pm1 : ∀ i : ℕ, (hi : i + 1 < len) →
    depth ⟨i + 1, hi⟩ = depth ⟨i, Nat.lt_of_succ_lt hi⟩ + 1 ∨
    depth ⟨i, Nat.lt_of_succ_lt hi⟩ = depth ⟨i + 1, hi⟩ + 1
  /-- Batch of range queries `(l, r)` with `l ≤ r < len`. -/
  queries : List (ℕ × ℕ)
  /-- Every query is a valid closed subrange of `[0, len)`. -/
  queries_valid : ∀ p ∈ queries, p.1 ≤ p.2 ∧ p.2 < len

/-- Total function view of `inp.depth` (`0` outside `[0, inp.len)`). -/
@[expose] def PM1RMQInput.depthFn (inp : PM1RMQInput) (i : ℕ) : ℕ :=
  if hi : i < inp.len then inp.depth ⟨i, hi⟩ else 0

/-- `inp.depthFn` satisfies `IsPM1` on `[0, inp.len)`. -/
theorem PM1RMQInput.isPM1_depthFn (inp : PM1RMQInput) : IsPM1 inp.depthFn inp.len := by
  intro i hi
  have hi' : i < inp.len := Nat.lt_of_succ_lt hi
  simp only [depthFn, hi, hi', ↓reduceDIte]
  exact inp.pm1 i hi

/-- Canonical word-list encoding of a `PM1RMQInput`: `[len, q, depth[0..len-1], queries...]`. -/
@[expose] def encodePM1Input (inp : PM1RMQInput) : List ℕ :=
  inp.len :: inp.queries.length ::
    (List.ofFn inp.depth ++ inp.queries.flatMap fun p => [p.1, p.2])

/-- Ground-truth batch answers computed by `pm1Query` on `inp`. -/
@[expose] def pm1BatchAnswers (inp : PM1RMQInput) : List ℕ :=
  inp.queries.map fun p => pm1Query inp.depthFn inp.len p.1 p.2

/-- Length of `encodePM1Input inp` equals `2 + inp.len + 2 * inp.queries.length`. -/
theorem length_encodePM1Input (inp : PM1RMQInput) :
    (encodePM1Input inp).length = 2 + inp.len + 2 * inp.queries.length := by
  have hflat : (inp.queries.flatMap fun p : ℕ × ℕ => [p.1, p.2]).length =
      2 * inp.queries.length := by
    induction inp.queries with
    | nil => simp
    | cons _ qs ih =>
      simp [ih]
      omega
  simp only [encodePM1Input, List.length_cons, List.length_append, List.length_ofFn, hflat]
  omega

/-- Length of `pm1BatchAnswers inp` equals `inp.queries.length`. -/
theorem length_pm1BatchAnswers (inp : PM1RMQInput) :
    (pm1BatchAnswers inp).length = inp.queries.length := by
  simp [pm1BatchAnswers]

/-- Every decoded answer in `pm1BatchAnswers inp` satisfies `IsRMQ`. -/
theorem isRMQ_decodeAnswer_pm1Batch (inp : PM1RMQInput) {j : ℕ} (hj : j < inp.queries.length) :
    ∃ idx, decodeAnswer (pm1BatchAnswers inp) j = some idx ∧
      IsRMQ inp.depthFn inp.queries[j].1 inp.queries[j].2 idx := by
  refine ⟨pm1Query inp.depthFn inp.len inp.queries[j].1 inp.queries[j].2, ?_, ?_⟩
  · simp [decodeAnswer, pm1BatchAnswers, hj]
  · have hv := inp.queries_valid inp.queries[j] (List.getElem_mem hj)
    exact isRMQ_pm1Query inp.len_pos inp.isPM1_depthFn hv.1 hv.2

/-- Memory invariant describing a completely constructed Farach-Colton–Bender `±1` RMQ index for
`D` of length `m ≥ 1` starting at `base`. -/
structure PM1IndexMem (D : ℕ → ℕ) (m base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Padded depth array `padD[0 .. paddedLen m - 1]` stored at `base`. -/
  pad_eq : ∀ i < paddedLen m, mem (base + i) = padDepth D m i
  /-- Floor-log₂ table `log2Tab[0 .. numBlocks m]` stored at `base + paddedLen m`. -/
  log_eq : ∀ i ≤ numBlocks m, mem (base + paddedLen m + i) = Nat.log 2 i
  /-- Four-Russians micro-block table `microTab` stored at
  `base + paddedLen m + numBlocks m + 1 + blockSize m`. -/
  micro_eq : ∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j
  /-- Block type masks `blockType[0 .. numBlocks m - 1]`. -/
  type_eq : ∀ blk < numBlocks m,
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + blk) =
      blockMask (padDepth D m) (blockSize m) (blk * blockSize m)
  /-- Macro sparse table `st[k, i]` for `k ≤ maxLog m` and `i + 2^k ≤ numBlocks m`. -/
  st_eq : ∀ k ≤ maxLog m, ∀ i, i + 2 ^ k ≤ numBlocks m →
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m +
      k * numBlocks m + i) = macroTable (padDepth D m) m k i

/-- Base address of the macro sparse table inside a `PM1IndexMem` starting at `base`. -/
@[expose] def pm1StBase (base m : ℕ) : ℕ :=
  base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m

/-- Total memory words occupied by the `±1` RMQ index of length `m`. -/
@[expose] def pm1IndexSpace (m : ℕ) : ℕ :=
  paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m +
    (maxLog m + 1) * numBlocks m

/-- The macro sparse table ends at exact address `base + pm1IndexSpace m`. -/
theorem pm1StBase_add_table_eq (base m : ℕ) :
    pm1StBase base m + (maxLog m + 1) * numBlocks m = base + pm1IndexSpace m := by
  unfold pm1StBase pm1IndexSpace
  omega

/-- `PM1IndexMem` transfers to any memory agreeing with `mem` below `base + pm1IndexSpace m`. -/
theorem PM1IndexMem.of_eq_lt {D : ℕ → ℕ} {m base : ℕ} {mem mem' : ℕ → ℕ}
    (hmem : PM1IndexMem D m base mem) (h : ∀ a < base + pm1IndexSpace m, mem' a = mem a) :
    PM1IndexMem D m base mem' := by
  have hsp : pm1IndexSpace m = paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m + (maxLog m + 1) * numBlocks m := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun mk hmk i hi j' hj' hij' => ?_,
    fun blk hblk => ?_, fun k hk i hi => ?_⟩
  · rw [h _ (by omega)]
    exact hmem.pad_eq i hi
  · rw [h _ (by omega)]
    exact hmem.log_eq i hi
  · have hlt_msz := microIdx_lt hmk hi hj'
    rw [h _ (by omega)]
    exact hmem.micro_eq mk hmk i hi j' hj' hij'
  · rw [h _ (by omega)]
    exact hmem.type_eq blk hblk
  · have h1 : k * numBlocks m + i < (maxLog m + 1) * numBlocks m := by
      have ha : (k + 1) * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
        Nat.mul_le_mul_right _ (by omega)
      have hb : i < numBlocks m := by
        have := Nat.two_pow_pos k
        omega
      nlinarith
    rw [h _ (by omega)]
    exact hmem.st_eq k hk i hi

/-- Linear space bound: for every `m ≥ 1`, `pm1IndexSpace m ≤ 10 * m + 1`. -/
theorem pm1IndexSpace_le {m : ℕ} (hm : 1 ≤ m) : pm1IndexSpace m ≤ 10 * m + 1 := by
  unfold pm1IndexSpace
  have h1 := paddedLen_lt_two_mul hm
  have h2 := numBlocks_le hm
  have h3 := blockSize_le hm
  have h4 := microTableSize_le hm
  have h5 := sparseTableSize_le hm
  omega

/-- Register invariant matching `PM1IndexMem D m base` during `±1` RMQ queries. -/
structure PM1Regs (m base : ℕ) (regs : Fin 28 → ℕ) : Prop where
  /-- `zero = 0`. -/
  h0 : regs zero = 0
  /-- `one = 1`. -/
  h1 : regs one = 1
  /-- `two = 2`. -/
  h2 : regs two = 2
  /-- `mLen = m`. -/
  hm : regs mLen = m
  /-- `blkSize = blockSize m`. -/
  hb : regs blkSize = blockSize m
  /-- `blkSq = blockSize m * blockSize m`. -/
  hbSq : regs blkSq = blockSize m * blockSize m
  /-- `numBlk = numBlocks m`. -/
  hnb : regs numBlk = numBlocks m
  /-- `padBase = base`. -/
  hpad : regs padBase = base
  /-- `logBase = base + paddedLen m`. -/
  hlog : regs logBase = base + paddedLen m
  /-- `microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m`. -/
  hmicro : regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m
  /-- `typeBase = microBase + numMasks m * (blockSize m * blockSize m)`. -/
  htype : regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m)
  /-- `stBase = typeBase + numBlocks m`. -/
  hst : regs stBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m

/-- `PM1Regs` transfers across any register file agreeing on indices `< 12`. -/
theorem PM1Regs.of_eq_lt12 {m base : ℕ} {r₁ r₂ : Fin 28 → ℕ}
    (h : PM1Regs m base r₁) (heq : ∀ reg : Fin 28, reg.val < 12 → r₂ reg = r₁ reg) :
    PM1Regs m base r₂ where
  h0 := (heq zero (by decide)).trans h.h0
  h1 := (heq one (by decide)).trans h.h1
  h2 := (heq two (by decide)).trans h.h2
  hm := (heq mLen (by decide)).trans h.hm
  hb := (heq blkSize (by decide)).trans h.hb
  hbSq := (heq blkSq (by decide)).trans h.hbSq
  hnb := (heq numBlk (by decide)).trans h.hnb
  hpad := (heq padBase (by decide)).trans h.hpad
  hlog := (heq logBase (by decide)).trans h.hlog
  hmicro := (heq microBase (by decide)).trans h.hmicro
  htype := (heq typeBase (by decide)).trans h.htype
  hst := (heq stBase (by decide)).trans h.hst

/-! ### Word-RAM `±1` RMQ Micro-Table Preprocessing Subprograms -/

/-- Phase 5.1: compute `b = blockSize m`, `b^2`, `numBlocks m`, `paddedLen m` (in `w4`),
`padBase`, and `logBase`. -/
private def pm1BlockParamsCode : Code .standard 28 := ram[
  w3 ← mLen;
  w4 ← zero;
  while one < w3 do [
    w3 ← w3 >>> one;
    w4 ← w4 + one
  ];
  blkSize ← w4 / two;
  if blkSize < one then [ blkSize ← one ] else [ blkSize ← blkSize ];
  blkSq ← blkSize * blkSize;
  w3 ← mLen + blkSize;
  w3 ← w3 - one;
  numBlk ← w3 / blkSize;
  w4 ← numBlk * blkSize;
  padBase ← w1;
  logBase ← padBase + w4 ]

/-- Phase 5.2: copy `D[0..m-1]` from `w0` to `padBase[0..m-1]` and pad `[m..mPad-1]` with `+1`
steps. -/
private def pm1PadCopyCode : Code .standard 28 := ram[
  w3 ← zero;
  while w3 < mLen do [
    w5 ← w0 + w3;
    w6 ← *w5;
    w5 ← padBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ];
  w5 ← padBase + mLen;
  w5 ← w5 - one;
  w6 ← *w5;
  while w3 < w4 do [
    w6 ← w6 + one;
    w5 ← padBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ] ]

/-- Phase 5.3: precompute `log2Tab[0..numBlk]` at `logBase`. -/
private def pm1LogTableCode : Code .standard 28 := ram[
  *logBase ← zero;
  w3 ← logBase + one;
  *w3 ← zero;
  w3 ← two;
  w4 ← numBlk + one;
  while w3 < w4 do [
    w5 ← w3 >>> one;
    w6 ← logBase + w5;
    w6 ← *w6;
    w6 ← w6 + one;
    w5 ← logBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ] ]

/-- Inner loop of Phase 5.4: fill `rel[0..b-1]` at `w0` for mask `w2`. -/
private def pm1RelFillCode : Code .standard 28 := ram[
  *w0 ← blkSize;
  w3 ← zero;
  w4 ← blkSize - one;
  w6 ← blkSize;
  while w3 < w4 do [
    w5 ← w2 >>> w3;
    w5 ← w5 &&& one;
    if w5 = one then [ w6 ← w6 + one ] else [ w6 ← w6 - one ];
    w3 ← w3 + one;
    w5 ← w0 + w3;
    *w5 ← w6
  ] ]

/-- Innermost `j`-loop of Phase 5.4: fill `microTab[mask, i, i..b-1]` at row `w7`. -/
private def pm1MicroJLoop : Code .standard 28 := ram[
  w8 ← w0 + w3;
  w6 ← *w8;
  w5 ← w3;
  w4 ← w3;
  while w4 < blkSize do [
    w8 ← w0 + w4;
    w8 ← *w8;
    if w8 < w6 then [
      w6 ← w8;
      w5 ← w4
    ] else [
      w6 ← w6
    ];
    w9 ← w7 + w4;
    *w9 ← w5;
    w4 ← w4 + one
  ] ]

/-- Middle `i`-loop of Phase 5.4: fill all `(i, j)` entries for mask `w2`. -/
private def pm1MicroILoop : Code .standard 28 := ram[
  w3 ← zero;
  w7 ← w2 * blkSq;
  w7 ← microBase + w7;
  while w3 < blkSize do [
    ⟪pm1MicroJLoop⟫;
    w7 ← w7 + blkSize;
    w3 ← w3 + one
  ] ]

/-- Phase 5.4: build the Four-Russians micro-block table `microTab` for all masks `0..2^(b-1)-1`
and `0 ≤ i ≤ j < b`. -/
private def pm1MicroTableCode : Code .standard 28 := ram[
  w0 ← logBase + numBlk;
  w0 ← w0 + one;
  microBase ← w0 + blkSize;
  w8 ← blkSize - one;
  w1 ← one <<< w8;
  w8 ← w1 * blkSq;
  typeBase ← microBase + w8;
  w2 ← zero;
  while w2 < w1 do [
    ⟪pm1RelFillCode⟫;
    ⟪pm1MicroILoop⟫;
    w2 ← w2 + one
  ] ]

/-- First four phases of `±1` RMQ preprocessing: block parameters, padded depth array, floor-`log₂`
table, and Four-Russians micro-block lookup table. -/
def pm1MicroPreprocCode : Code .standard 28 :=
  .seq pm1BlockParamsCode <|
  .seq pm1PadCopyCode <|
  .seq pm1LogTableCode pm1MicroTableCode

/-- `pm1MicroPreprocCode` never reads physical word width. -/
theorem pm1MicroPreprocCode_not_readsWidth : ¬pm1MicroPreprocCode.ReadsWidth := by decide

/-- `pm1MicroPreprocCode` is deterministic (`rand`-free). -/
theorem pm1MicroPreprocCode_isRandFree : pm1MicroPreprocCode.IsRandFree := by decide

/-! ### Execution Specifications for Micro-Table Preprocessing -/

private theorem pm1BlockParamsCode_spec {w m depthBase base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase) (hw1 : x.regs w1 = base) :
    ∃ y, ExecWithin w pm1BlockParamsCode x y (4 * m + 16) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 28, r.val < 4 ∨ (12 ≤ r.val ∧ r.val < 18) → y.regs r = x.regs r) ∧
      y.regs w0 = depthBase ∧
      y.regs blkSize = blockSize m ∧
      y.regs blkSq = blockSize m * blockSize m ∧
      y.regs numBlk = numBlocks m ∧
      y.regs w4 = paddedLen m ∧
      y.regs padBase = base ∧
      y.regs logBase = base + paddedLen m := by
  have hlog_lt : Nat.log 2 m < m := Nat.log_lt_self 2 (by omega)
  have hb_pos : 1 ≤ blockSize m := blockSize_pos m
  have hb_le : blockSize m ≤ m := blockSize_le hm
  have hbsq_le : blockSize m * blockSize m ≤ m := by
    have h1 := microTableSize_le hm
    have h2 : 1 ≤ numMasks m := Nat.two_pow_pos _
    nlinarith
  have hnb_le : numBlocks m ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  wram_exec * [pm1BlockParamsCode, h0, h1, h2, hm_reg, hw0, hw1]
  wram_loop_invariant
    (fun z => z.mem = x.mem ∧ 1 ≤ z.regs w3 ∧ z.regs w3 ≤ m ∧
      z.regs w4 + Nat.log 2 (z.regs w3) = Nat.log 2 m)
    measure (fun z => Nat.log 2 (z.regs w3)) cost 2 [hm]
  · intro vr mem ⟨hsm, hs3_ge, hs3_le, hs_sum⟩ hc
    have hgt1 : 1 < vr w3 := by
      wram_simp [h1] at hc
      exact hc
    have hshr : vr w3 >>> 1 = vr w3 / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hlog_step : Nat.log 2 (vr w3) = Nat.log 2 (vr w3 / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by omega)
    wram_exec * [h1, hshr]
    exact ⟨⟨by wram_simp [hsm],
        by
          wram_simp
          omega,
        by
          wram_simp
          omega,
        by
          wram_simp
          omega⟩,
      by
        wram_simp
        omega⟩
  · intro vr mem ⟨hzm, hz3_ge, _, hz_sum⟩ hnc
    have hz3_eq : vr w3 = 1 := by
      wram_simp [h1] at hnc
      omega
    have hzw4 : vr w4 = Nat.log 2 m := by
      rw [hz3_eq, Nat.log_one_right, add_zero] at hz_sum
      exact hz_sum
    have hpres : ∀ r : Fin 28, r.val < 4 ∨ (12 ≤ r.val ∧ r.val < 18) →
        Code.Preserves r
          ((Code.op (Op.bin BinOp.shiftRight w3 w3 one)).seq
            (Code.op (Op.bin BinOp.add w4 w4 one))) ∧
        r ≠ w3 ∧ r ≠ w4 ∧ r ≠ blkSize ∧ r ≠ blkSq ∧ r ≠ numBlk ∧ r ≠ padBase ∧ r ≠ logBase := by
      intro r hr
      revert r hr
      decide +kernel
    have hblk_params : ∀ b' : ℕ, b' = blockSize m →
        b' * b' = blockSize m * blockSize m ∧
        (m + b' - 1) / b' = numBlocks m ∧
        (m + b' - 1) / b' * b' = paddedLen m := fun b' hb' => by
      subst hb'
      exact ⟨rfl, rfl, rfl⟩
    wram_exec * [hzw4, h0, h1, h2, hm_reg, hw0, hw1]
    · have hb1 : 1 = blockSize m := by
        unfold blockSize
        omega
      obtain ⟨_, hnb_eq, hmp_eq⟩ := hblk_params 1 hb1
      simp only [Nat.add_sub_cancel] at hnb_eq hmp_eq
      refine ⟨by wram_simp [hzm], fun r hr => ?_, by wram_simp [hw0],
        by wram_simp [hb1], by wram_simp [← hb1], by wram_simp [hnb_eq],
        by wram_simp [hmp_eq], by wram_simp, by wram_simp [hmp_eq]⟩
      obtain ⟨hp, hw3, hw4, hblk, hblkSq, hnb, hpad, hlog⟩ := hpres r hr
      wram_simp [hw3, hw4, hblk, hblkSq, hnb, hpad, hlog, Data.havoc_regs_of_preserves hp]
    · have hb_eq : Nat.log 2 m / 2 = blockSize m := by
        unfold blockSize
        omega
      obtain ⟨hbsq_eq, hnb_eq, hmp_eq⟩ := hblk_params (Nat.log 2 m / 2) hb_eq
      refine ⟨by wram_simp [hzm], fun r hr => ?_, by wram_simp [hw0],
        by wram_simp [hb_eq], by wram_simp [hbsq_eq], by wram_simp [hnb_eq],
        by wram_simp [hmp_eq], by wram_simp, by wram_simp [hmp_eq]⟩
      obtain ⟨hp, hw3, hw4, hblk, hblkSq, hnb, hpad, hlog⟩ := hpres r hr
      wram_simp [hw3, hw4, hblk, hblkSq, hnb, hpad, hlog, Data.havoc_regs_of_preserves hp]
    all_goals
      have hb_eq : Nat.log 2 m / 2 = blockSize m := by
        unfold blockSize
        omega
      obtain ⟨_, _, hmp_eq⟩ := hblk_params (Nat.log 2 m / 2) hb_eq
      try rw [hmp_eq]
      try rw [hb_eq]
      fits

private theorem pm1PadCopyCode_spec {w m depthBase base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hdisj : depthBase + m ≤ base)
    (hfit : Fits w (base + 10 * m + 2))
    (hfitD : Fits w (D (m - 1) + blockSize m))
    {x : Data 28}
    (hD : ∀ i < m, x.mem (depthBase + i) = D i)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase)
    (hpad : x.regs padBase = base) (hw4 : x.regs w4 = paddedLen m) :
    ∃ y, ExecWithin w pm1PadCopyCode x y (14 * m + 8) ∧
      (∀ i < paddedLen m, y.mem (base + i) = padDepth D m i) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + paddedLen m) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  have hmp_ge : m ≤ paddedLen m := le_paddedLen hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmp_sub : paddedLen m - m < blockSize m := by
    unfold paddedLen numBlocks
    have hb := blockSize_pos m
    have hmul : (m + blockSize m - 1) / blockSize m * blockSize m ≤ m + blockSize m - 1 :=
      Nat.div_mul_le_self _ _
    omega
  wram_exec * [pm1PadCopyCode, h0, h1, hm_reg, hw0, hpad, hw4]
  wram_loop_count
    (fun j z => (∀ i < j, z.mem (base + i) = D i) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + j) → z.mem a = x.mem a))
    limit m cost 5 [hm_reg, Nat.zero_le]
  · intro j hlt vr mem hj ⟨hzm, hzout⟩
    have hmem_src : mem (depthBase + j) = D j := by
      rw [hzout (depthBase + j) (by omega)]
      exact hD j hlt
    wram_exec * [h1, hw0, hpad, hj, hmem_src]
    obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := D) hzm hzout rfl
    exact ⟨by wram_simp [hj],
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hm',
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hout'⟩
  · intro vr₁ mem₁ hw3₁ ⟨hz1m, hz1out⟩
    have hmem_last : mem₁ (base + m - 1) = D (m - 1) := by
      have heq : base + m - 1 = base + (m - 1) := by omega
      rw [heq]
      exact hz1m (m - 1) (by omega)
    wram_exec * [h1, hm_reg, hpad, hw4, hmem_last]
    wram_loop_count
      (fun j z => m ≤ j ∧ z.regs w6 = D (m - 1) + (j - m) ∧
        (∀ i < j, z.mem (base + i) = padDepth D m i) ∧
        (∀ a, ¬(base ≤ a ∧ a < base + j) → z.mem a = x.mem a))
      limit (paddedLen m) cost 4 [hw4, hw3₁, hmp_ge]
    · refine ⟨le_rfl, fun i hi => ?_, hz1out⟩
      rw [padDepth_of_lt D hi]
      exact hz1m i hi
    · intro j hlt vr mem hj ⟨hj_ge, hzw6, hzm, hzout⟩
      wram_exec * [h1, hpad, hj, hzw6]
      have hpad_val : D (m - 1) + (j - m) + 1 = padDepth D m j := by
        unfold padDepth
        have hnotlt : ¬(j < m) := by omega
        simp only [hnotlt, ↓reduceIte]
        omega
      obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := padDepth D m)
        (z := Function.update mem (base + j) (D (m - 1) + (j - m) + 1)) hzm hzout
        (by rw [hpad_val])
      exact ⟨by wram_simp [hj], by omega,
        by
          wram_simp
          omega,
        by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hm',
        by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hout'⟩
    · intro vr mem _ ⟨_, hym, hyout⟩
      refine ⟨by omega, hym, hyout, fun r hr => ?_⟩
      obtain ⟨hw3, hw5, hw6⟩ : r ≠ w3 ∧ r ≠ w5 ∧ r ≠ w6 := by
        revert r hr
        decide +kernel
      rw [Data.havoc_regs_of_preserves (by
        revert r hr
        decide +kernel)]
      wram_simp [hw3, hw5, hw6]
      rw [Data.havoc_regs_of_preserves (by
        revert r hr
        decide +kernel)]
      wram_simp [hw3]

private theorem pm1LogTableCode_spec {w m base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hnb : x.regs numBlk = numBlocks m) (hlog : x.regs logBase = base + paddedLen m) :
    ∃ y, ExecWithin w pm1LogTableCode x y (9 * m + 7) ∧
      (∀ i ≤ numBlocks m, y.mem (base + paddedLen m + i) = Nat.log 2 i) ∧
      (∀ a, ¬(base + paddedLen m ≤ a ∧ a < base + paddedLen m + (numBlocks m + 1)) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  set lb := base + paddedLen m
  set nb := numBlocks m
  have hnb_pos : 1 ≤ nb := numBlocks_pos hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  wram_exec * [pm1LogTableCode, h0, h1, h2, hnb, hlog]
  wram_loop_count
    (fun j z => 2 ≤ j ∧
      (∀ i < j, z.mem (lb + i) = Nat.log 2 i) ∧
      (∀ a, ¬(lb ≤ a ∧ a < lb + j) → z.mem a = x.mem a))
    limit (nb + 1) cost 7
  · refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · rcases i with _ | _ | i
      · update_simp
      · update_simp
      · omega
    · update_simp
  · intro j hlt vr mem hj ⟨hj2, hzm, hzout⟩
    have hshr : j >>> 1 = j / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hhalf_lt : j / 2 < j := Nat.div_lt_self (by omega) (by decide)
    have hmem_half : mem (lb + j / 2) = Nat.log 2 (j / 2) := hzm (j / 2) hhalf_lt
    have hlog_eq : Nat.log 2 (j / 2) + 1 = Nat.log 2 j :=
      (Nat.log_of_one_lt_of_le (by decide) (by omega)).symm
    have hlog_le : Nat.log 2 j ≤ j := le_of_lt (Nat.log_lt_self 2 (by omega))
    wram_exec * [h1, hlog, hj, hshr, hmem_half]
    obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := Nat.log 2)
      (z := Function.update mem (lb + j) (Nat.log 2 (j / 2) + 1))
      hzm hzout (by rw [hlog_eq])
    exact ⟨by wram_simp [hj], by omega,
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hm',
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hout'⟩
  · intro vr mem _ ⟨_, hym, hyout⟩
    refine ⟨by omega, fun i hi => hym i (by omega), hyout, fun r hr => ?_⟩
    obtain ⟨hw3, hw4⟩ : r ≠ w3 ∧ r ≠ w4 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hw3, hw4]

private theorem pm1RelFillCode_spec {w b relBase mk : ℕ} (hb : 1 ≤ b)
    (hfit_rel : Fits w (relBase + b)) (hfit_b : Fits w (2 * b)) (hfit_mk : Fits w mk)
    {z : Data 28}
    (hz0 : z.regs zero = 0) (hz1 : z.regs one = 1) (hzb : z.regs blkSize = b)
    (hzw0 : z.regs w0 = relBase) (hzw2 : z.regs w2 = mk) :
    ∃ s, ExecWithin w pm1RelFillCode z s (11 * (b - 1) + 6) ∧
      (∀ r : Fin 28, r.val < 21 → s.regs r = z.regs r) ∧
      (∀ u < b, s.mem (relBase + u) = relDepth b mk u) ∧
      (∀ a, ¬(relBase ≤ a ∧ a < relBase + b) → s.mem a = z.mem a) := by
  wram_exec * [pm1RelFillCode, hz0, hz1, hzb, hzw0, hzw2]
  wram_loop_count
    (fun t s => t ≤ b - 1 ∧ s.regs w6 = relDepth b mk t ∧
      (∀ u ≤ t, s.mem (relBase + u) = relDepth b mk u) ∧
      (∀ a, ¬(relBase ≤ a ∧ a < relBase + (t + 1)) → s.mem a = z.mem a))
    limit (b - 1) cost 9 [Nat.zero_le]
  · refine ⟨by wram_simp [relDepth], fun u hu => ?_, fun a ha => ?_⟩
    · have hu0 : u = 0 := by omega
      subst hu0
      update_simp [relDepth]
    · update_simp
  · intro t hlt vr mem ht ⟨ht_le, hsw6, hsm, hsout⟩
    have hshr_le : mk >>> t ≤ mk := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _
    have hbit_eq : (mk >>> t) &&& 1 = if mk.testBit t then 1 else 0 := by
      rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      by_cases h : mk / 2 ^ t % 2 = 1
      · simp [h]
      · have h0' : mk / 2 ^ t % 2 = 0 := by omega
        simp [h0']
    have hrel_bnd := relDepth_bounds b mk t (by omega)
    have hbit_le : (mk >>> t) &&& 1 ≤ 1 := by
      rw [hbit_eq]
      split_ifs <;> omega
    wram_exec * [hz1, hzw0, hzw2, ht, hsw6, hbit_eq]
    · have htb : mk.testBit t = true := by
        by_contra hf
        simp only [Bool.not_eq_true] at hf
        simp [hf] at hc
      have hnext : relDepth b mk (t + 1) = relDepth b mk t + 1 := by simp [relDepth, htb]
      refine ⟨by wram_simp [ht], by omega, by wram_simp [hnext], fun u hu => ?_, fun a ha => ?_⟩
      · by_cases hue : u = t + 1
        · subst hue
          update_simp
          exact hnext.symm
        · update_simp
          exact hsm u (by omega)
      · update_simp
        exact hsout a (by omega)
    · have htb : mk.testBit t = false := by
        by_contra ht'
        simp only [Bool.not_eq_false] at ht'
        simp [ht'] at hc
      have hnext : relDepth b mk (t + 1) = relDepth b mk t - 1 := by simp [relDepth, htb]
      refine ⟨by wram_simp [ht], by omega, by wram_simp [hnext], fun u hu => ?_, fun a ha => ?_⟩
      · by_cases hue : u = t + 1
        · subst hue
          update_simp
          exact hnext.symm
        · update_simp
          exact hsm u (by omega)
      · update_simp
        exact hsout a (by omega)
  · intro vr mem _ ⟨_, _, hsm, hsout⟩
    refine ⟨by omega, fun r hr => ?_, fun u hu => hsm u (by omega),
      fun a ha => hsout a (by omega)⟩
    obtain ⟨hr3, hr4, hr6⟩ : r ≠ w3 ∧ r ≠ w4 ∧ r ≠ w6 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hr3, hr4, hr6]

private theorem pm1MicroJLoop_spec {w b relBase rowBase mk ii : ℕ}
    (hii : ii < b) (hdisj : relBase + b ≤ rowBase)
    (hfit_row : Fits w (rowBase + b))
    {s : Data 28}
    (hs1 : s.regs one = 1) (hsb : s.regs blkSize = b)
    (hsw0 : s.regs w0 = relBase) (hsw3 : s.regs w3 = ii) (hsw7 : s.regs w7 = rowBase)
    (hsrel : ∀ u < b, s.mem (relBase + u) = relDepth b mk u) :
    ∃ t, ExecWithin w pm1MicroJLoop s t (14 * b + 6) ∧
      (∀ r : Fin 28, r.val < 22 ∨ r = w7 → t.regs r = s.regs r) ∧
      (∀ j' < b, ii ≤ j' → t.mem (rowBase + j') = microEntry b mk ii j') ∧
      (∀ a, ¬(rowBase + ii ≤ a ∧ a < rowBase + b) → t.mem a = s.mem a) := by
  have hmem_ii : s.mem (relBase + ii) = relDepth b mk ii := hsrel ii hii
  wram_exec * [pm1MicroJLoop, hs1, hsb, hsw0, hsw3, hsw7, hmem_ii]
  wram_loop_count
    (fun jj t => ii ≤ jj ∧ jj ≤ b ∧
      (∀ _ : ii < jj, t.regs w5 = microEntry b mk ii (jj - 1) ∧
        t.regs w6 = relDepth b mk (microEntry b mk ii (jj - 1))) ∧
      (jj = ii → t.regs w5 = ii ∧ t.regs w6 = relDepth b mk ii) ∧
      (∀ j' < jj, ii ≤ j' → t.mem (rowBase + j') = microEntry b mk ii j') ∧
      (∀ a, ¬(rowBase + ii ≤ a ∧ a < rowBase + jj) → t.mem a = s.mem a))
    limit b cost 12 [hsb, hsw3]
  · exact ⟨le_rfl, hii.le, fun _ h1 h2 => by omega⟩
  · intro jj hjj_lt vr mem hjj ⟨hjj_ge, hjj_le, htpos, hteq, htmic, htout⟩
    have hmem_jj : mem (relBase + jj) = relDepth b mk jj := by
      rw [htout _ (by omega)]
      exact hsrel jj hjj_lt
    have hstep_val :
        (if relDepth b mk jj < vr w6 then jj else vr w5) = microEntry b mk ii jj := by
      by_cases hji : jj = ii
      · obtain ⟨h5, h6⟩ := hteq hji
        rw [h5, h6, hji]
        simp [microEntry, rmqArgmin, rmqArgminAux]
      · obtain ⟨h5, h6⟩ := htpos (by omega)
        rw [h5, h6]
        have hd : jj - ii = (jj - 1 - ii) + 1 := by omega
        have hjj_eq : ii + (jj - 1 - ii) + 1 = jj := by omega
        unfold microEntry rmqArgmin
        rw [hd]
        dsimp only [rmqArgminAux]
        rw [hjj_eq]
    wram_exec * [hs1, hsw0, hsw7, hjj, hmem_jj]
    · have hme : jj = microEntry b mk ii jj := by simpa only [hc, ↓reduceIte] using hstep_val
      refine ⟨by wram_simp [hjj], by omega, by omega, fun _ => ?_, fun _ => by omega,
        fun j' hj'1 hj'2 => ?_, fun a ha => ?_⟩
      · constructor
        · wram_simp
          exact hme
        · wram_simp
          rw [← hme]
      · by_cases hje : j' = jj
        · subst hje
          update_simp
          exact hme
        · update_simp
          exact htmic j' (by omega) hj'2
      · update_simp
        exact htout a (by omega)
    · have hme : vr w5 = microEntry b mk ii jj := by simpa only [hc, ↓reduceIte] using hstep_val
      have hval_eq : vr w6 = relDepth b mk (microEntry b mk ii jj) := by
        by_cases hji : jj = ii
        · obtain ⟨h5, h6⟩ := hteq hji
          rw [← hme, h5, h6]
        · obtain ⟨h5, h6⟩ := htpos (by omega)
          rw [← hme, h5, h6]
      refine ⟨by wram_simp [hjj], by omega, by omega,
        fun _ => ⟨by wram_simp [hme], by wram_simp [hval_eq]⟩,
        fun _ => by omega, fun j' hj'1 hj'2 => ?_, fun a ha => ?_⟩
      · by_cases hje : j' = jj
        · subst hje
          update_simp
          exact hme
        · update_simp
          exact htmic j' (by omega) hj'2
      · update_simp
        exact htout a (by omega)
  · intro vr mem _ ⟨_, _, _, _, htmic, htout⟩
    refine ⟨by omega, fun r hr => ?_, htmic, htout⟩
    obtain ⟨hr4, hr5, hr6, hr8⟩ : r ≠ w4 ∧ r ≠ w5 ∧ r ≠ w6 ∧ r ≠ w8 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hr4, hr5, hr6, hr8]

private theorem pm1MicroILoop_spec {w b relBase mb mk : ℕ} (hb : 1 ≤ b)
    (hdisj : relBase + b ≤ mb) (hfit_end : Fits w (mb + (mk + 1) * (b * b)))
    {s1 : Data 28}
    (hs0 : s1.regs zero = 0) (hs1 : s1.regs one = 1)
    (hsb : s1.regs blkSize = b) (hsbSq : s1.regs blkSq = b * b)
    (hsmb : s1.regs microBase = mb) (hsw0 : s1.regs w0 = relBase) (hsw2 : s1.regs w2 = mk)
    (hsrel : ∀ u < b, s1.mem (relBase + u) = relDepth b mk u) :
    ∃ s2, ExecWithin w pm1MicroILoop s1 s2 (14 * (b * b) + 10 * b + 5) ∧
      (∀ r : Fin 28, r.val < 21 → s2.regs r = s1.regs r) ∧
      (∀ i < b, ∀ j < b, i ≤ j →
        s2.mem (mb + (mk * b + i) * b + j) = microEntry b mk i j) ∧
      (∀ a, ¬(mb + mk * (b * b) ≤ a ∧ a < mb + (mk + 1) * (b * b)) → s2.mem a = s1.mem a) := by
  have hmk_le : mk * (b * b) + b * b = (mk + 1) * (b * b) := by ring
  wram_exec * [pm1MicroILoop, hs0, hs1, hsb, hsbSq, hsmb, hsw0, hsw2]
  wram_loop_count
    (fun ii s => ii ≤ b ∧ s.regs w7 = mb + (mk * b + ii) * b ∧
      (∀ u < b, s.mem (relBase + u) = relDepth b mk u) ∧
      (∀ i' < ii, ∀ j' < b, i' ≤ j' →
        s.mem (mb + (mk * b + i') * b + j') = microEntry b mk i' j') ∧
      (∀ a, ¬(mb + mk * (b * b) ≤ a ∧ a < mb + (mk * b + ii) * b) → s.mem a = s1.mem a))
    limit b cost (14 * b + 8) [hsb, Nat.zero_le]
  · exact ⟨by ring, hsrel⟩
  · intro ii hii_lt vr mem hii ⟨hii_le, hsw7, hsrel', hsmic, hsout⟩
    have hrow_next : mb + (mk * b + ii) * b + b = mb + (mk * b + (ii + 1)) * b := by ring
    have hrow_le : (mk * b + (ii + 1)) * b ≤ (mk + 1) * (b * b) := by
      have h1 : (mk * b + (ii + 1)) * b ≤ (mk * b + b) * b := Nat.mul_le_mul_right b (by omega)
      have h2 : (mk * b + b) * b = (mk + 1) * (b * b) := by ring
      omega
    have h_i1 : ii + 1 ≤ (mk + 1) * (b * b) := by
      have : ii + 1 ≤ b * b := le_trans hii_lt (Nat.le_mul_self b)
      have : 1 * (b * b) ≤ (mk + 1) * (b * b) := Nat.mul_le_mul_right _ (by omega)
      omega
    wram_call (pm1MicroJLoop_spec (relBase := relBase)
        (rowBase := mb + (mk * b + ii) * b) (mk := mk)
        hii_lt (by omega) (by fits) (by wram_simp [hs1]) (by wram_simp [hsb])
        (by wram_simp [hsw0]) (by wram_simp [hii]) (by wram_simp [hsw7])
        (by simpa only [Data.havoc_mem] using hsrel')) with t ⟨htf, htmic, htout⟩
    have ht1 : t.regs one = 1 := (htf one (by decide)).trans (by wram_simp [hs1])
    have htb : t.regs blkSize = b := (htf blkSize (by decide)).trans (by wram_simp [hsb])
    have htw3 : t.regs w3 = ii := (htf w3 (by decide)).trans (by wram_simp [hii])
    have htw7 : t.regs w7 = mb + (mk * b + ii) * b :=
      (htf w7 (Or.inr rfl)).trans (by wram_simp [hsw7])
    wram_exec * [ht1, htb, htw3, htw7]
    refine ⟨by wram_simp, by omega, by wram_simp [hrow_next],
      fun u hu => by wram_simp [htout (relBase + u) (by omega), hsrel' u hu],
      fun i' hi' j' hj' hij' => ?_, fun a ha => ?_⟩
    · wram_simp
      by_cases hie : i' = ii
      · subst hie
        exact htmic j' hj' hij'
      · have h1 : (mk * b + i') * b + b = (mk * b + (i' + 1)) * b := by ring
        have h2 : (mk * b + (i' + 1)) * b ≤ (mk * b + ii) * b :=
          Nat.mul_le_mul_right b (by omega)
        rw [htout _ (by omega), Data.havoc_mem]
        exact hsmic i' (by omega) j' hj' hij'
    · wram_simp
      have hbase_le : mk * (b * b) ≤ (mk * b + ii) * b := by
        have : mk * b * b = mk * (b * b) := by ring
        have : mk * b * b ≤ (mk * b + ii) * b := Nat.mul_le_mul_right b (by omega)
        omega
      have ha_out : ¬(mb + (mk * b + ii) * b + ii ≤ a ∧ a < mb + (mk * b + ii) * b + b) := by
        rw [← hrow_next] at ha
        omega
      rw [htout a ha_out, Data.havoc_mem]
      exact hsout a (by
        have hstep : (mk * b + ii) * b + b = (mk * b + (ii + 1)) * b := by ring
        omega)
  · intro vr mem _ ⟨_, _, _, hs2mic, hs2out⟩
    have hmul : (mk * b + b) * b = (mk + 1) * (b * b) := by ring
    refine ⟨by nlinarith, fun r hr => ?_, hs2mic, fun a ha => hs2out a (hmul ▸ ha)⟩
    obtain ⟨hw3, hw7⟩ : r ≠ w3 ∧ r ≠ w7 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hw3, hw7]

private theorem pm1MicroTableCode_spec {w m base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hb : x.regs blkSize = blockSize m) (hbSq : x.regs blkSq = blockSize m * blockSize m)
    (hnb : x.regs numBlk = numBlocks m) (hlog : x.regs logBase = base + paddedLen m) :
    ∃ y, ExecWithin w pm1MicroTableCode x y (56 * m + 12) ∧
      (∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j) ∧
      (∀ a, ¬(base + paddedLen m + (numBlocks m + 1) ≤ a ∧
        a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r ≠ microBase → r ≠ typeBase → r.val < 18 → y.regs r = x.regs r) ∧
      y.regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m ∧
      y.regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) := by
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set relBase := base + paddedLen m + (nb + 1)
  set mb := relBase + b
  set tb := mb + nm * (b * b)
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmicro_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hnm_pos : 1 ≤ nm := Nat.two_pow_pos _
  have hnm_le : nm ≤ m := by
    have : 1 ≤ b * b := Nat.mul_pos hb_pos hb_pos
    nlinarith
  have hshl : 1 <<< (b - 1) = nm := by
    rw [Nat.shiftLeft_eq, one_mul]
    rfl
  wram_exec * [pm1MicroTableCode, h0, h1, hb, hbSq, hnb, hlog, hshl]
  wram_loop_count
    (fun msk z =>
      (∀ mk < msk, ∀ i < b, ∀ j < b, i ≤ j →
        z.mem (mb + (mk * b + i) * b + j) = microEntry b mk i j) ∧
      (∀ a, ¬(relBase ≤ a ∧ a < mb + msk * (b * b)) → z.mem a = x.mem a))
    limit nm cost (54 * (b * b)) [Nat.zero_le]
  · intro mk hmsk_lt vr mem hmk ⟨hzmicro, hzout⟩
    have hmk_end : (mk + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by omega)
    wram_call (pm1RelFillCode_spec (relBase := relBase) (mk := mk)
        hb_pos (by fits) (by fits) (by fits)
        (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [hb])
        (by
          wram_simp [relBase]
          omega)
        (by wram_simp [hmk])) with s1 ⟨hs1f, hs1m, hs1out⟩
    have hs1_0 : s1.regs zero = 0 := (hs1f zero (by decide)).trans (by wram_simp [h0])
    have hs1_1 : s1.regs one = 1 := (hs1f one (by decide)).trans (by wram_simp [h1])
    have hs1_mb : s1.regs microBase = mb :=
      (hs1f microBase (by decide)).trans (by
        wram_simp [mb, relBase]
        omega)
    have hs1_w0 : s1.regs w0 = relBase :=
      (hs1f w0 (by decide)).trans (by
        wram_simp [relBase]
        omega)
    have hs1_w2 : s1.regs w2 = mk := (hs1f w2 (by decide)).trans (by wram_simp [hmk])
    wram_call (pm1MicroILoop_spec hb_pos (by omega) (by fits)
        hs1_0 hs1_1 ((hs1f blkSize (by decide)).trans (by wram_simp [hb]))
        ((hs1f blkSq (by decide)).trans (by wram_simp [hbSq]))
        hs1_mb hs1_w0 hs1_w2 hs1m) with s2 ⟨hs2f, hs2mic, hs2out⟩
    have hs2_1 : s2.regs one = 1 := (hs2f one (by decide)).trans hs1_1
    have hs2_w2 : s2.regs w2 = mk := (hs2f w2 (by decide)).trans hs1_w2
    wram_exec * [hs2_1, hs2_w2]
    have htime : 11 * (b - 1) + 6 + (14 * (b * b) + 10 * b + 5) + 1 ≤ 54 * (b * b) := by
      have h1 : b ≤ b * b := Nat.le_mul_self b
      have h2 : 1 ≤ b * b := Nat.mul_pos hb_pos hb_pos
      omega
    refine ⟨by omega, by wram_simp, fun mk' hmk' i hi j hj hij => ?_, fun a ha => ?_⟩
    · wram_simp
      by_cases hmke : mk' = mk
      · subst hmke
        exact hs2mic i hi j hj hij
      · have hbound := microIdx_lt (by omega : mk' < mk) hi hj
        rw [hs2out _ (by omega), hs1out _ (by omega), Data.havoc_mem]
        exact hzmicro mk' (by omega) i hi j hj hij
    · wram_simp
      have hmul : (mk + 1) * (b * b) = mk * (b * b) + b * b := by ring
      rw [hs2out a (by omega), hs1out a (by omega), Data.havoc_mem]
      exact hzout a (by omega)
  · intro vr mem _ ⟨hymic, hyout⟩
    have htime : 8 + (nm * (54 * (b * b) + 2) + 2) ≤ 56 * m + 12 := by
      have h1 : nm ≤ nm * (b * b) := Nat.le_mul_of_pos_right nm (Nat.mul_pos hb_pos hb_pos)
      nlinarith
    refine ⟨by omega, hymic, hyout, fun r hrm hrt hr18 => ?_,
      by
        wram_simp [mb, relBase]
        omega,
      by
        wram_simp [tb, mb, relBase]
        omega⟩
    have hpres : Code.Preserves r
        (pm1RelFillCode.seq (pm1MicroILoop.seq (Code.op (Op.bin BinOp.add w2 w2 one)))) := by
      revert r hrm hrt hr18
      decide +kernel
    obtain ⟨hw0, hw1, hw2, hw8⟩ : r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w2 ∧ r ≠ w8 := by
      revert r hr18
      decide +kernel
    rw [Data.havoc_regs_of_preserves hpres]
    wram_simp [hw0, hw1, hw2, hw8, hrm, hrt]

/-- Execution certificate for `pm1MicroPreprocCode`: fills the padded depth array, floor-`log₂`
table, and Four-Russians micro-block table in `83 * m + 43` instructions. -/
theorem pm1MicroPreprocCode_spec {w m depthBase base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hdisj : depthBase + m ≤ base)
    (hfit : Fits w (base + 10 * m + 2)) (hfitD : Fits w (D (m - 1) + blockSize m))
    {x : Data 28}
    (hD : ∀ i < m, x.mem (depthBase + i) = D i)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase) (hw1 : x.regs w1 = base) :
    ∃ y, ExecWithin w pm1MicroPreprocCode x y (83 * m + 43) ∧
      (∀ i < paddedLen m, y.mem (base + i) = padDepth D m i) ∧
      (∀ i ≤ numBlocks m, y.mem (base + paddedLen m + i) = Nat.log 2 i) ∧
      (∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m)) → y.mem a = x.mem a) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs mLen = m ∧
      y.regs blkSize = blockSize m ∧ y.regs blkSq = blockSize m * blockSize m ∧
      y.regs numBlk = numBlocks m ∧ y.regs padBase = base ∧
      y.regs logBase = base + paddedLen m ∧
      y.regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m ∧
      y.regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) ∧
      (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → y.regs r = x.regs r) := by
  obtain ⟨y1, he1, hm1, hr1, hw01, hb1, hbsq1, hnb1, hw41, hpad1, hlog1⟩ :=
    pm1BlockParamsCode_spec hm hfit h0 h1 h2 hm_reg hw0 hw1
  have hr1_0 : y1.regs zero = 0 := (hr1 zero (by decide)).trans h0
  have hr1_1 : y1.regs one = 1 := (hr1 one (by decide)).trans h1
  have hr1_2 : y1.regs two = 2 := (hr1 two (by decide)).trans h2
  have hr1_m : y1.regs mLen = m := (hr1 mLen (by decide)).trans hm_reg
  obtain ⟨y2, he2, hpad2, hout2, hr2⟩ :=
    pm1PadCopyCode_spec hm hdisj hfit hfitD (hm1 ▸ hD) hr1_0 hr1_1 hr1_m hw01 hpad1 hw41
  obtain ⟨y3, he3, hlog3, hout3, hr3⟩ :=
    pm1LogTableCode_spec hm hfit ((hr2 zero (by decide)).trans hr1_0)
      ((hr2 one (by decide)).trans hr1_1) ((hr2 two (by decide)).trans hr1_2)
      ((hr2 numBlk (by decide)).trans hnb1) ((hr2 logBase (by decide)).trans hlog1)
  obtain ⟨y4, he4, hmic4, hout4, hr4, hmb4, htb4⟩ :=
    pm1MicroTableCode_spec hm hfit
      ((hr3 zero (by decide)).trans ((hr2 zero (by decide)).trans hr1_0))
      ((hr3 one (by decide)).trans ((hr2 one (by decide)).trans hr1_1))
      ((hr3 blkSize (by decide)).trans ((hr2 blkSize (by decide)).trans hb1))
      ((hr3 blkSq (by decide)).trans ((hr2 blkSq (by decide)).trans hbsq1))
      ((hr3 numBlk (by decide)).trans ((hr2 numBlk (by decide)).trans hnb1))
      ((hr3 logBase (by decide)).trans ((hr2 logBase (by decide)).trans hlog1))
  have hkeep : ∀ r : Fin 28, r ≠ microBase → r ≠ typeBase → r.val < 18 →
      y4.regs r = y1.regs r := fun r hrm hrt hr18 =>
    (hr4 r hrm hrt hr18).trans ((hr3 r hr18).trans (hr2 r hr18))
  refine ⟨y4, (he1.seq (he2.seq (he3.seq he4))).mono (by omega), fun i hi => ?_, fun i hi => ?_,
    hmic4, fun a ha => ?_,
    (hkeep zero (by decide) (by decide) (by decide)).trans hr1_0,
    (hkeep one (by decide) (by decide) (by decide)).trans hr1_1,
    (hkeep two (by decide) (by decide) (by decide)).trans hr1_2,
    (hkeep mLen (by decide) (by decide) (by decide)).trans hr1_m,
    (hkeep blkSize (by decide) (by decide) (by decide)).trans hb1,
    (hkeep blkSq (by decide) (by decide) (by decide)).trans hbsq1,
    (hkeep numBlk (by decide) (by decide) (by decide)).trans hnb1,
    (hkeep padBase (by decide) (by decide) (by decide)).trans hpad1,
    (hkeep logBase (by decide) (by decide) (by decide)).trans hlog1,
    hmb4, htb4, fun r hr12 hr18 => ?_⟩
  · rw [hout4 _ (by omega), hout3 _ (by omega)]
    exact hpad2 i hi
  · rw [hout4 _ (by omega)]
    exact hlog3 i hi
  · rw [hout4 a (by omega), hout3 a (by omega), hout2 a (by omega), hm1]
  · have hrm : r ≠ microBase := fun h => by
      subst h
      dsimp [microBase] at hr12
      omega
    have hrt : r ≠ typeBase := fun h => by
      subst h
      dsimp [typeBase] at hr12
      omega
    exact (hkeep r hrm hrt hr18).trans (hr1 r (Or.inr ⟨hr12, hr18⟩))

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
