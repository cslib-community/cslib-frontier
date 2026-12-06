/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.ArrayFill
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.Reindex
import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Two-Pass In-Place Value Permutation and Sorted-Merge Pointer Builder

Implements and certifies a generic higher-order two-pass in-place value permutation routine
(`twoPassValPermProg`) via `SlotRelocSpec`, its concrete bit-packed specialization
(`permutePackedProg`), and a sorted two-pointer merge that constructs bit-packed `next`/`prev`
partial-bijection arrays (`buildNextPrevMergeProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ValPermArrays`,
  `Cslib.DataStructure.Dictionary.WordRAM.PackedPermEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.NextPrevMergeEnv`: Word-RAM environment structures.
* `Cslib.DataStructure.Dictionary.WordRAM.EncPtrs`: bit-packed optional pointer encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.ValPermGraph`,
  `Cslib.DataStructure.Dictionary.WordRAM.ValPermArraysValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.SlotRelocSpec`,
  `Cslib.DataStructure.Dictionary.WordRAM.NextPrevMergeValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.BuildNextPrevMergePre`: graph and relocation specs.
* `Cslib.DataStructure.Dictionary.WordRAM.twoPassValPermProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.permutePackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.buildNextPrevMergeProg`: `Memory.Prog` algorithms.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.twoPassValPermProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_twoPassValPermProg`: framed triple and exact
  realization for `twoPassValPermProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.permutePackedProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_permutePackedProg`: framed triple and exact
  realization for `permutePackedProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.buildNextPrevMergeProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_buildNextPrevMergeProg`: framed triple and
  exact realization for `buildNextPrevMergeProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Structures, Encodings, Regions, and Specifications -/

/-- Arrays holding the bit-packed partial-bijection graph `next`/`prev` and 1-bit `done` flags. -/
structure ValPermArrays where
  /-- Base address of the packed `next` pointer array (`0` = none, `j + 1` = `some j`). -/
  nextBase : ℕ
  /-- Base address of the packed `prev` pointer array (`0` = none, `i + 1` = `some i`). -/
  prevBase : ℕ
  /-- Base address of the 1-bit packed `done` array. -/
  doneBase : ℕ
  /-- Word length of the `done` array (`packedWords len 1 w`). -/
  doneWords : ℕ
  /-- Number of logical slots. -/
  len : ℕ
  /-- Bit-width of encoded pointers (`len < 2 ^ ptrBits`, `ptrBits ≤ w`). -/
  ptrBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 7-word encoding of `ValPermArrays`. -/
word_enc_structure encValPermArrays : ValPermArrays where
  nextBase : wordWords,
  prevBase : wordWords,
  doneBase : wordWords,
  doneWords : wordWords,
  len : wordWords,
  ptrBits : wordWords,
  w : wordWords

instance : WordEncoding ValPermArrays := ⟨7, encValPermArrays⟩

private structure OpenPathState where
  mode : ℕ
  k : ℕ
  cur : ℕ
  deriving DecidableEq

private word_enc_structure encOpenPathState : OpenPathState where
  mode : wordWords,
  k : wordWords,
  cur : wordWords

private instance : WordEncoding OpenPathState := ⟨3, encOpenPathState⟩

private structure CycleState where
  mode : ℕ
  k : ℕ
  start : ℕ
  pending : ℕ
  cur : ℕ
  saved : ℕ
  deriving DecidableEq

private word_enc_structure encCycleState : CycleState where
  mode : wordWords,
  k : wordWords,
  start : wordWords,
  pending : wordWords,
  cur : wordWords,
  saved : wordWords

private instance : WordEncoding CycleState := ⟨6, encCycleState⟩

/-- Environment for permuting a bit-packed value array using a packed `dst` index table. -/
structure PackedPermEnv where
  /-- Base address of the packed value array of capacity `cap`. -/
  valsBase : ℕ
  /-- Base address of the packed destination-index array of length `len`. -/
  dstBase : ℕ
  /-- Number of value slots in `valsBase` (`len ≤ cap`). -/
  cap : ℕ
  /-- Number of active items to permute. -/
  len : ℕ
  /-- Bit-width per value (`≤ w`; when `0`, value I/O is skipped). -/
  valBits : ℕ
  /-- Bit-width per destination index (`≤ w`). -/
  idxBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 7-word encoding of `PackedPermEnv`. -/
word_enc_structure encPackedPermEnv : PackedPermEnv where
  valsBase : wordWords,
  dstBase : wordWords,
  cap : wordWords,
  len : wordWords,
  valBits : wordWords,
  idxBits : wordWords,
  w : wordWords

instance : WordEncoding PackedPermEnv := ⟨7, encPackedPermEnv⟩

/-- Environment for building `next`/`prev` relocation pointers by merging two sorted key arrays. -/
structure NextPrevMergeEnv where
  /-- Base address of the strictly sorted old keys. -/
  oldKeyBase : ℕ
  /-- Base address of the old slot indices. -/
  oldIdxBase : ℕ
  /-- Base address of the strictly sorted new keys. -/
  newKeyBase : ℕ
  /-- Base address of the new slot indices. -/
  newIdxBase : ℕ
  /-- Base address of the output `next` pointer array. -/
  nextBase : ℕ
  /-- Base address of the output `prev` pointer array. -/
  prevBase : ℕ
  /-- Word length of each pointer array (`packedWords len ptrBits w`). -/
  ptrWords : ℕ
  /-- Total slot capacity (`oldLen ≤ len`, `newLen ≤ len`, `len < 2 ^ ptrBits`). -/
  len : ℕ
  /-- Number of old entries. -/
  oldLen : ℕ
  /-- Number of new entries. -/
  newLen : ℕ
  /-- Bit-width per key (`≤ w`). -/
  keyBits : ℕ
  /-- Bit-width per slot index (`≤ w`). -/
  idxBits : ℕ
  /-- Bit-width per pointer (`≤ w`). -/
  ptrBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 14-word encoding of `NextPrevMergeEnv`. -/
word_enc_structure encNextPrevMergeEnv : NextPrevMergeEnv where
  oldKeyBase : wordWords,
  oldIdxBase : wordWords,
  newKeyBase : wordWords,
  newIdxBase : wordWords,
  nextBase : wordWords,
  prevBase : wordWords,
  ptrWords : wordWords,
  len : wordWords,
  oldLen : wordWords,
  newLen : wordWords,
  keyBits : wordWords,
  idxBits : wordWords,
  ptrBits : wordWords,
  w : wordWords

instance : WordEncoding NextPrevMergeEnv := ⟨14, encNextPrevMergeEnv⟩

/-- Memory at `b` encodes `fn` as `0` (`none`) or `j + 1` (`some j`). -/
@[expose] def EncPtrs (b pB w len : ℕ) (fn : Fin len → Option (Fin len)) (m : ℕ → ℕ) : Prop :=
  ∀ i : Fin len, readPacked b pB w m i.val = (fn i).elim 0 (·.val + 1)

namespace ValPermArrays

/-- Word region occupied by a `ptrBits`-packed array of length `a.len` starting at `b`. -/
@[expose, region_simps] def ptrReg (a : ValPermArrays) (b : ℕ) : Set ℕ :=
  Set.Ico b (b + packedWords a.len a.ptrBits a.w)

/-- Word region occupied by the `next` array. -/
@[expose, region_simps] def nextReg (a : ValPermArrays) : Set ℕ := a.ptrReg a.nextBase

/-- Word region occupied by the `prev` array. -/
@[expose, region_simps] def prevReg (a : ValPermArrays) : Set ℕ := a.ptrReg a.prevBase

/-- Word region occupied by the `done` bitmap. -/
@[expose, region_simps] def doneReg (a : ValPermArrays) : Set ℕ :=
  Set.Ico a.doneBase (a.doneBase + a.doneWords)

/-- Combined region of `next`, `prev`, and `done`. -/
@[expose, region_simps] def arrReg (a : ValPermArrays) : Set ℕ :=
  a.nextReg ∪ a.prevReg ∪ a.doneReg

end ValPermArrays

namespace PackedPermEnv

/-- Word region occupied by `valsBase` (empty when `valBits = 0`). -/
@[expose, region_simps] def valsReg (p : PackedPermEnv) : Set ℕ :=
  if 0 < p.valBits then Set.Ico p.valsBase (p.valsBase + packedWords p.cap p.valBits p.w) else ∅

/-- Word region occupied by `dstBase` (empty when `valBits = 0`). -/
@[expose, region_simps] def dstReg (p : PackedPermEnv) : Set ℕ :=
  if 0 < p.valBits then Set.Ico p.dstBase (p.dstBase + packedWords p.len p.idxBits p.w) else ∅

end PackedPermEnv

namespace NextPrevMergeEnv

/-- Input word region occupied by active old/new key and index arrays. -/
@[expose, region_simps] def inReg (e : NextPrevMergeEnv) : Set ℕ :=
  (if 0 < e.oldLen then
    Set.Ico e.oldKeyBase (e.oldKeyBase + packedWords e.oldLen e.keyBits e.w) ∪
    Set.Ico e.oldIdxBase (e.oldIdxBase + packedWords e.oldLen e.idxBits e.w)
  else ∅) ∪
  (if 0 < e.newLen then
    Set.Ico e.newKeyBase (e.newKeyBase + packedWords e.newLen e.keyBits e.w) ∪
    Set.Ico e.newIdxBase (e.newIdxBase + packedWords e.newLen e.idxBits e.w)
  else ∅)

/-- Output word region occupied by `nextBase`. -/
@[expose, region_simps] def nextReg (e : NextPrevMergeEnv) : Set ℕ :=
  Set.Ico e.nextBase (e.nextBase + e.ptrWords)

/-- Output word region occupied by `prevBase`. -/
@[expose, region_simps] def prevReg (e : NextPrevMergeEnv) : Set ℕ :=
  Set.Ico e.prevBase (e.prevBase + e.ptrWords)

/-- Combined output word region `nextReg ∪ prevReg`. -/
@[expose, region_simps] def outReg (e : NextPrevMergeEnv) : Set ℕ :=
  e.nextReg ∪ e.prevReg

end NextPrevMergeEnv

/-- Partial bijection graph predicate relating `nF` and `pF`. -/
structure ValPermGraph (len : ℕ) (nF pF : Fin len → Option (Fin len)) : Prop where
  /-- `nF i = some j` iff `pF j = some i`. -/
  next_iff_prev : ∀ i j, nF i = some j ↔ pF j = some i

/-- Validity of the `ValPermArrays` memory layout and `EncPtrs` encodings. -/
structure ValPermArraysValid (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : a.w = w
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : a.ptrBits ≤ w
  /-- Number of slots fits strictly inside `2 ^ ptrBits`. -/
  len_lt : a.len < 2 ^ a.ptrBits
  /-- `doneWords` equals `packedWords a.len 1 w`. -/
  doneWords_eq : a.doneWords = packedWords a.len 1 w
  /-- All pointer/bitmap regions lie below the frontier. -/
  arr_lt : ∀ x ∈ a.arrReg, x < s.frontier
  /-- `nextReg`, `prevReg`, and `doneReg` are pairwise disjoint. -/
  disj : List.Pairwise Disjoint [a.nextReg, a.prevReg, a.doneReg]
  /-- `nextBase` encodes `nF`. -/
  next_enc : EncPtrs a.nextBase a.ptrBits w a.len nF s.mem
  /-- `prevBase` encodes `pF`. -/
  prev_enc : EncPtrs a.prevBase a.ptrBits w a.len pF s.mem

/-- Higher-order specification of read/write slot operations `(rO, wN)` for two-pass permutation. -/
structure SlotRelocSpec {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop)
    (w : ℕ) (a : ValPermArrays) (env : Env) (nF : Fin a.len → Option (Fin a.len))
    (sR : Set ℕ) (Inv : Memory.State → Prop) (VOk : ℕ → Prop)
    (oV nV : Fin a.len → Memory.State → ℕ) (cR cW : ℕ) : Prop where
  /-- Slot write region is disjoint from `a.arrReg`. -/
  disj_arr : Disjoint sR a.arrReg
  /-- Every admissible value fits in `w` bits. -/
  valOk_fits : ∀ v, VOk v → Fits w v
  /-- Modifying `a.doneReg` preserves `Inv`, `oV`, and `nV`. -/
  done_pres : ∀ t t', Inv t → Memory.WellFormed w t' → t'.frontier = t.frontier →
    Memory.Modifies a.doneReg t t' → Inv t' ∧ (∀ i, oV i t' = oV i t) ∧ (∀ i, nV i t' = nV i t)
  /-- `rO (env, i)` is read-only and returns `oV i t`. -/
  read_spec : ∀ t (i : Fin a.len), Inv t → Memory.WellFormed w t →
    rS w (env, i.val) t ∧
    Memory.FramedTriple w t (rO (env, i.val)) cR ∅ fun r t' => r = oV i t ∧ t' = t
  /-- `wN ((env, i), v)` writes `nV i := v`, preserving other `nV` and all non-target `oV`. -/
  write_spec : ∀ t (i : Fin a.len) v, Inv t → Memory.WellFormed w t → VOk v →
    wS w ((env, i.val), v) t ∧
    Memory.FramedTriple w t (wN ((env, i.val), v)) cW sR fun _ t' =>
      (t'.frontier = t.frontier ∧ Memory.WellFormed w t') ∧ Inv t' ∧ nV i t' = v ∧
      (∀ j ≠ i, nV j t' = nV j t) ∧ (∀ j, nF i ≠ some j → oV j t' = oV j t)

/-- Validity predicate for `buildNextPrevMergeProg`. -/
structure NextPrevMergeValid (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : e.w = w
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- Key bit-width fits in a machine word. -/
  keyBits_le : e.keyBits ≤ w
  /-- Index bit-width fits in a machine word. -/
  idxBits_le : e.idxBits ≤ w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : e.ptrBits ≤ w
  /-- Capacity `len` is strictly below `2 ^ ptrBits`. -/
  len_lt : e.len < 2 ^ e.ptrBits
  /-- `oldLen ≤ len`. -/
  oldLen_le : e.oldLen ≤ e.len
  /-- `newLen ≤ len`. -/
  newLen_le : e.newLen ≤ e.len
  /-- `ptrWords` matches `packedWords len ptrBits w`. -/
  ptrWords_eq : e.ptrWords = packedWords e.len e.ptrBits w
  /-- All input and output regions lie below the frontier. -/
  all_lt : ∀ x ∈ e.inReg ∪ e.outReg, x < s.frontier
  /-- `nextReg` and `prevReg` are disjoint. -/
  disj_out : Disjoint e.nextReg e.prevReg
  /-- `outReg` and `inReg` are disjoint. -/
  disj_io : Disjoint e.outReg e.inReg

/-- Exact realization precondition for `buildNextPrevMergeProg`. -/
@[expose] def BuildNextPrevMergePre (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State) : Prop :=
  NextPrevMergeValid w e s ∧
  (∀ a < e.oldLen, readPacked e.oldIdxBase e.idxBits w s.mem a < e.len) ∧
  (∀ b < e.newLen, readPacked e.newIdxBase e.idxBits w s.mem b < e.len)

/-! ## `Memory.Prog` Implementations -/

private def openPathStepProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (x : (ValPermArrays × Env) × OpenPathState) : Memory.Prog OpenPathState := do
  let z0 ← (pure 0 : Memory.Prog ℕ)
  let a := x.1.1
  let env := x.1.2
  let st := x.2
  if st.mode = z0 then
    let d ← readPackedGenProg (((a.doneBase, 0), (1, a.w)), st.k)
    if d = z0 then
      let nx ← readPackedGenProg (((a.nextBase, 0), (a.ptrBits, a.w)), st.k)
      if nx = z0 then
        let v ← rO (env, st.k)
        wN ((env, st.k), v)
        writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.k), 1)
        let pv ← readPackedGenProg (((a.prevBase, 0), (a.ptrBits, a.w)), st.k)
        if pv = z0 then pure ⟨0, st.k + 1, 0⟩ else pure ⟨1, st.k, pv - 1⟩
      else
        pure ⟨0, st.k + 1, 0⟩
    else
      pure ⟨0, st.k + 1, 0⟩
  else
    let v ← rO (env, st.cur)
    wN ((env, st.cur), v)
    writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.cur), 1)
    let pv ← readPackedGenProg (((a.prevBase, 0), (a.ptrBits, a.w)), st.cur)
    if pv = z0 then pure ⟨0, st.k + 1, 0⟩ else pure ⟨1, st.k, pv - 1⟩

private def cycleStepProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (x : (ValPermArrays × Env) × CycleState) : Memory.Prog CycleState := do
  let z0 ← (pure 0 : Memory.Prog ℕ)
  let a := x.1.1
  let env := x.1.2
  let st := x.2
  if st.mode = z0 then
    let d ← readPackedGenProg (((a.doneBase, 0), (1, a.w)), st.k)
    if d = z0 then
      let sv ← rO (env, st.k)
      let nx ← readPackedGenProg (((a.nextBase, 0), (a.ptrBits, a.w)), st.k)
      if nx = z0 then pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
      else pure ⟨1, st.k, st.k, st.k, nx - 1, sv⟩
    else
      pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
  else
    if st.cur = st.start then
      wN ((env, st.pending), st.saved)
      writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.pending), 1)
      pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
    else
      let v ← rO (env, st.cur)
      wN ((env, st.pending), st.saved)
      writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.pending), 1)
      let nx ← readPackedGenProg (((a.nextBase, 0), (a.ptrBits, a.w)), st.cur)
      if nx = z0 then pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
      else pure ⟨1, st.k, st.start, st.cur, nx - 1, v⟩

/-- Generic two-pass in-place value permutation: clears `done`, resolves open paths backward from
sinks, and resolves remaining cycles forward along `next`. -/
def twoPassValPermProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (d : ValPermArrays × Env) : Memory.Prog Unit := do
  fillConstProg d.1.doneBase 0 d.1.doneWords
  let _ ← boundedWhile (fun d st => st.k < d.1.len) (openPathStepProg rO wN) d (2 * d.1.len)
    ⟨0, 0, 0⟩
  let _ ← boundedWhile (fun d st => st.k < d.1.len) (cycleStepProg rO wN) d (3 * d.1.len)
    ⟨0, 0, 0, 0, 0, 0⟩
  pure ()

private def openPathStepSafe {Env : Type} (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (w : ℕ) (x : (ValPermArrays × Env) × OpenPathState) (s : Memory.State) : Prop :=
  let a := x.1.1
  let env := x.1.2
  let st := x.2
  a.w = w ∧ 0 < w ∧ a.ptrBits ≤ w ∧ Fits w a.len ∧ a.doneBase + a.doneWords ≤ s.frontier ∧
  if st.mode = 0 then
    st.k < a.len ∧ Fits w (st.k + 1) ∧ a.doneBase + packedWords a.len 1 w ≤ s.frontier ∧
    (readPacked a.doneBase 1 w s.mem st.k = 0 →
      a.nextBase + packedWords a.len a.ptrBits w ≤ s.frontier ∧
      (readPacked a.nextBase a.ptrBits w s.mem st.k = 0 →
        rS w (env, st.k) s ∧
        let v := (Memory.spec 0).clientResult s (rO (env, st.k))
        let s₁ := (Memory.spec 0).clientState s (rO (env, st.k))
        let s₂ := (Memory.spec 0).clientState s₁ (wN ((env, st.k), v))
        wS w ((env, st.k), v) s₁ ∧
        a.doneBase + packedWords a.len 1 w ≤ s₂.frontier ∧
        a.prevBase + packedWords a.len a.ptrBits w ≤ s₂.frontier))
  else
    st.cur < a.len ∧ Fits w (st.k + 1) ∧ a.doneBase + packedWords a.len 1 w ≤ s.frontier ∧
    rS w (env, st.cur) s ∧
    let v := (Memory.spec 0).clientResult s (rO (env, st.cur))
    let s₁ := (Memory.spec 0).clientState s (rO (env, st.cur))
    let s₂ := (Memory.spec 0).clientState s₁ (wN ((env, st.cur), v))
    wS w ((env, st.cur), v) s₁ ∧
    a.doneBase + packedWords a.len 1 w ≤ s₂.frontier ∧
    a.prevBase + packedWords a.len a.ptrBits w ≤ s₂.frontier

private def cycleStepSafe {Env : Type} (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (w : ℕ) (x : (ValPermArrays × Env) × CycleState) (s : Memory.State) : Prop :=
  let a := x.1.1
  let env := x.1.2
  let st := x.2
  a.w = w ∧ 0 < w ∧ a.ptrBits ≤ w ∧ Fits w a.len ∧ a.doneBase + a.doneWords ≤ s.frontier ∧
  if st.mode = 0 then
    st.k < a.len ∧ Fits w (st.k + 1) ∧ a.doneBase + packedWords a.len 1 w ≤ s.frontier ∧
    (readPacked a.doneBase 1 w s.mem st.k = 0 →
      rS w (env, st.k) s ∧
      let s₁ := (Memory.spec 0).clientState s (rO (env, st.k))
      a.nextBase + packedWords a.len a.ptrBits w ≤ s₁.frontier)
  else
    Fits w (st.k + 1) ∧ st.pending < a.len ∧
    if st.cur = st.start then
      wS w ((env, st.pending), st.saved) s ∧
      let s₁ := (Memory.spec 0).clientState s (wN ((env, st.pending), st.saved))
      a.doneBase + packedWords a.len 1 w ≤ s₁.frontier
    else
      st.cur < a.len ∧
      rS w (env, st.cur) s ∧
      let s₁ := (Memory.spec 0).clientState s (rO (env, st.cur))
      wS w ((env, st.pending), st.saved) s₁ ∧
      let s₂ := (Memory.spec 0).clientState s₁ (wN ((env, st.pending), st.saved))
      a.doneBase + packedWords a.len 1 w ≤ s₂.frontier ∧
      let s₃ := (Memory.spec 0).clientState s₂
        (writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.pending), 1))
      a.nextBase + packedWords a.len a.ptrBits w ≤ s₃.frontier

/-- Precondition of `twoPassValPermProg` for exact-basis realization. -/
def TwoPassValPermPre {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop)
    (w : ℕ) (d : ValPermArrays × Env) (s : Memory.State) : Prop :=
  let a := d.1
  a.w = w ∧ 0 < w ∧ a.ptrBits ≤ w ∧ Fits w a.len ∧ a.doneBase + a.doneWords ≤ s.frontier ∧
  let s₁ := (Memory.spec 0).clientState s (fillConstProg a.doneBase 0 a.doneWords)
  whileSafe (fun d st => st.k < d.1.len) (openPathStepProg rO wN)
    (openPathStepSafe rS wS rO wN) w d (2 * a.len) ⟨0, 0, 0⟩ s₁ ∧
  let s₂ := (Memory.spec 0).clientState s₁
    (boundedWhile (fun d st => st.k < d.1.len) (openPathStepProg rO wN) d (2 * a.len) ⟨0, 0, 0⟩)
  whileSafe (fun d st => st.k < d.1.len) (cycleStepProg rO wN)
    (cycleStepSafe rS wS rO wN) w d (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂

private def permReadProg (x : PackedPermEnv × ℕ) : Memory.Prog ℕ :=
  if 0 < x.1.valBits then
    readPackedGenProg (((x.1.valsBase, 0), (x.1.valBits, x.1.w)), x.2)
  else
    pure 0

private def permWriteProg (x : (PackedPermEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  if 0 < x.1.1.valBits then do
    let d ← readPackedGenProg (((x.1.1.dstBase, 0), (x.1.1.idxBits, x.1.1.w)), x.1.2)
    writePackedGenProg ((((x.1.1.valsBase, 0), (x.1.1.valBits, x.1.1.w)), d), x.2)
  else
    pure ()

private def permReadSafe (w : ℕ) (x : PackedPermEnv × ℕ) (s : Memory.State) : Prop :=
  0 < x.1.valBits → x.1.w = w ∧ 0 < w ∧ x.1.valBits ≤ w ∧ x.2 < x.1.cap ∧
    x.1.valsBase + packedWords x.1.cap x.1.valBits w ≤ s.frontier

private def permWriteSafe (w : ℕ) (x : (PackedPermEnv × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let e := x.1.1
  0 < e.valBits → e.w = w ∧ 0 < w ∧ e.idxBits ≤ w ∧ e.valBits ≤ w ∧
    x.1.2 < e.len ∧ readPacked e.dstBase e.idxBits w s.mem x.1.2 < e.cap ∧
    e.dstBase + packedWords e.len e.idxBits w ≤ s.frontier ∧
    e.valsBase + packedWords e.cap e.valBits w ≤ s.frontier

/-- In-place permutation of bit-packed values at `p.valsBase` along `p.dstBase`. -/
def permutePackedProg (d : ValPermArrays × PackedPermEnv) : Memory.Prog Unit :=
  twoPassValPermProg permReadProg permWriteProg d

/-- Precondition of `permutePackedProg` for exact-basis realization. -/
def PermutePackedPre (w : ℕ) (d : ValPermArrays × PackedPermEnv) (s : Memory.State) : Prop :=
  TwoPassValPermPre permReadProg permWriteProg permReadSafe permWriteSafe w d s

private def mergeStepProg (x : NextPrevMergeEnv × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let e := x.1
  let po := x.2.1
  let pn := x.2.2
  let ko ← readPackedGenProg (((e.oldKeyBase, 0), (e.keyBits, e.w)), po)
  let kn ← readPackedGenProg (((e.newKeyBase, 0), (e.keyBits, e.w)), pn)
  if ko < kn then
    pure (po + 1, pn)
  else if kn < ko then
    if pn + 1 = e.newLen then pure (e.oldLen, pn + 1) else pure (po, pn + 1)
  else
    let io ← readPackedGenProg (((e.oldIdxBase, 0), (e.idxBits, e.w)), po)
    let inew ← readPackedGenProg (((e.newIdxBase, 0), (e.idxBits, e.w)), pn)
    writePackedGenProg ((((e.nextBase, 0), (e.ptrBits, e.w)), io), inew + 1)
    writePackedGenProg ((((e.prevBase, 0), (e.ptrBits, e.w)), inew), io + 1)
    if pn + 1 = e.newLen then pure (e.oldLen, pn + 1) else pure (po + 1, pn + 1)

/-- Build bit-packed `next` and `prev` relocation pointer arrays by merging two sorted arrays. -/
def buildNextPrevMergeProg (e : NextPrevMergeEnv) : Memory.Prog Unit := do
  fillConstProg e.nextBase 0 e.ptrWords
  fillConstProg e.prevBase 0 e.ptrWords
  let po0 := if e.newLen = 0 then e.oldLen else 0
  let _ ← boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e
    (e.oldLen + e.newLen) (po0, 0)
  pure ()

/-! ## Basic Graph & Region Helpers -/

private theorem ValPermArraysValid.disj_pairs {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s : Memory.State}
    (ha : ValPermArraysValid w a nF pF s) :
    Disjoint a.nextReg a.prevReg ∧ Disjoint a.nextReg a.doneReg ∧ Disjoint a.prevReg a.doneReg := by
  have h := ha.disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem ValPermArraysValid.bounds {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s : Memory.State}
    (ha : ValPermArraysValid w a nF pF s) :
    a.nextBase + packedWords a.len a.ptrBits w ≤ s.frontier ∧
    a.prevBase + packedWords a.len a.ptrBits w ≤ s.frontier ∧
    a.doneBase + a.doneWords ≤ s.frontier := by
  have hw := ha.w_eq
  have hptr (b : ℕ) (hsub : a.ptrReg b ⊆ a.arrReg) :
      b + packedWords a.len a.ptrBits w ≤ s.frontier := by
    by_contra hgt
    have hm : b + packedWords a.len a.ptrBits w - 1 ∈ a.ptrReg b := by
      simp only [ValPermArrays.ptrReg, hw, Set.mem_Ico]
      have : 0 < packedWords a.len a.ptrBits w := by simp [packedWords]
      omega
    have := ha.arr_lt _ (hsub hm)
    omega
  refine ⟨hptr _ (fun _ h => by simp [ValPermArrays.arrReg, ValPermArrays.nextReg, h]),
    hptr _ (fun _ h => by simp [ValPermArrays.arrReg, ValPermArrays.prevReg, h]), ?_⟩
  by_contra hgt
  have hm : a.doneBase + a.doneWords - 1 ∈ a.doneReg := by
    simp only [ValPermArrays.doneReg, Set.mem_Ico]
    have : 0 < a.doneWords := ha.doneWords_eq ▸ by simp [packedWords]
    omega
  have := ha.arr_lt _ (Or.inr hm)
  omega

private theorem ValPermArraysValid.of_modifies {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t : Memory.State} {sR : Set ℕ}
    (ha : ValPermArraysValid w a nF pF s₀) (hdisj : Disjoint sR a.arrReg)
    (hfr : t.frontier = s₀.frontier) (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t) :
    EncPtrs a.nextBase a.ptrBits w a.len nF t.mem ∧
    EncPtrs a.prevBase a.ptrBits w a.len pF t.mem ∧
    a.nextBase + packedWords a.len a.ptrBits w ≤ t.frontier ∧
    a.prevBase + packedWords a.len a.ptrBits w ≤ t.frontier ∧
    a.doneBase + a.doneWords ≤ t.frontier := by
  have hdj := ha.disj_pairs
  have hbd := ha.bounds
  have hn_disj : Disjoint (a.doneReg ∪ sR) a.nextReg :=
    Disjoint.union_left hdj.2.1.symm (Disjoint.mono_right (fun _ h => Or.inl (Or.inl h)) hdisj)
  have hp_disj : Disjoint (a.doneReg ∪ sR) a.prevReg :=
    Disjoint.union_left hdj.2.2.symm (Disjoint.mono_right (fun _ h => Or.inl (Or.inr h)) hdisj)
  refine ⟨fun i => ?_, fun i => ?_, hfr ▸ hbd.1, hfr ▸ hbd.2.1, hfr ▸ hbd.2.2⟩
  · rw [← ha.next_enc i]
    exact readPacked_congr ha.w_pos (fun x hx => hmod.mem_eq_of_disjoint hn_disj
      (ha.arr_lt x (Or.inl (Or.inl (by
        simpa [ValPermArrays.nextReg, ValPermArrays.ptrReg, ha.w_eq] using hx))))
      (by simpa [ValPermArrays.nextReg, ValPermArrays.ptrReg, ha.w_eq] using hx)) i.isLt
  · rw [← ha.prev_enc i]
    exact readPacked_congr ha.w_pos (fun x hx => hmod.mem_eq_of_disjoint hp_disj
      (ha.arr_lt x (Or.inl (Or.inr (by
        simpa [ValPermArrays.prevReg, ValPermArrays.ptrReg, ha.w_eq] using hx))))
      (by simpa [ValPermArrays.prevReg, ValPermArrays.ptrReg, ha.w_eq] using hx)) i.isLt

private theorem ValPermGraph.next_inj {len : ℕ} {nF pF : Fin len → Option (Fin len)}
    (hg : ValPermGraph len nF pF) {i₁ i₂ j : Fin len} (h₁ : nF i₁ = some j)
    (h₂ : nF i₂ = some j) : i₁ = i₂ := by
  have hp1 := (hg.next_iff_prev i₁ j).mp h₁
  have hp2 := (hg.next_iff_prev i₂ j).mp h₂
  exact Option.some.inj (hp1.symm.trans hp2)

private theorem readPacked_done_le_one (b w : ℕ) (m : ℕ → ℕ) (i : ℕ) :
    readPacked b 1 w m i ≤ 1 := by
  have := readPacked_lt b 1 w m i
  omega

private theorem undone_sum_write_one {a : ValPermArrays} {w : ℕ} {mem : ℕ → ℕ}
    (hw : 0 < w) (x : Fin a.len) (hx0 : readPacked a.doneBase 1 w mem x.val = 0) :
    (∑ i : Fin a.len,
        (1 - readPacked a.doneBase 1 w (writePacked a.doneBase 1 w mem x.val 1) i.val)) +
      1 = ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem i.val) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  rw [readPacked_writePacked_self _ _ _ _ _ (by decide : 1 < 2 ^ 1), hx0]
  have hcongr : ∑ i ∈ Finset.univ.erase x,
      (1 - readPacked a.doneBase 1 w (writePacked a.doneBase 1 w mem x.val 1) i.val) =
      ∑ i ∈ Finset.univ.erase x, (1 - readPacked a.doneBase 1 w mem i.val) :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i.val ≠ x.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
      rw [readPacked_writePacked_of_ne hw _ hne]
  rw [hcongr]
  omega

/-! ## Pass 1: Open-Path Resolution (`openPathStepProg`) -/

private structure OpenInv (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : OpenPathState) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  inv : Inv t
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t
  mode_le : st.mode ≤ 1
  k_le : st.k ≤ a.len
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀
  oV_undone : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀
  fwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem j.val = 1
  bwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t.mem j.val = 1 →
    readPacked a.doneBase 1 w t.mem i.val = 1 ∨ (st.mode = 1 ∧ i.val = st.cur)
  sinks : ∀ i : Fin a.len, nF i = none → i.val < st.k →
    readPacked a.doneBase 1 w t.mem i.val = 1
  mode1 : st.mode = 1 → st.k < a.len ∧ ∃ curFin : Fin a.len, curFin.val = st.cur ∧
    readPacked a.doneBase 1 w t.mem curFin.val = 0 ∧
    (∃ succ : Fin a.len, nF curFin = some succ ∧ readPacked a.doneBase 1 w t.mem succ.val = 1) ∧
    ∀ i : Fin a.len, nF i = none → i.val ≤ st.k → readPacked a.doneBase 1 w t.mem i.val = 1

private theorem undone_sum_drop_step {a : ValPermArrays} {w : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (u : Fin a.len) (hu0 : readPacked a.doneBase 1 w mem u.val = 0)
    (hdone : ∀ i : Fin a.len, readPacked a.doneBase 1 w mem' i.val =
      if i = u then 1 else readPacked a.doneBase 1 w mem i.val) :
    (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem' i.val)) + 1 =
      ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem i.val) := by
  have heq : (fun i : Fin a.len => 1 - readPacked a.doneBase 1 w mem' i.val) =
      fun i : Fin a.len => 1 - readPacked a.doneBase 1 w
        (writePacked a.doneBase 1 w mem u.val 1) i.val := by
    funext i
    rw [hdone i]
    by_cases hiu : i = u
    · subst hiu
      simp [readPacked_writePacked_self _ _ _ _ _ (by decide : 1 < 2 ^ 1)]
    · simp [hiu, readPacked_writePacked_of_ne hw _ (Fin.val_ne_of_ne hiu)]
  rw [heq]
  exact undone_sum_write_one hw u hu0

private theorem vp_done_write_post {w : ℕ} {a : ValPermArrays}
    {s₀ t t₂ t₃ : Memory.State} {Inv : Memory.State → Prop}
    {oV nV : Fin a.len → Memory.State → ℕ}
    (hw : 0 < w)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hdone₂ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val)
    (u : Fin a.len) {saved : ℕ} (hsaved : saved = oV u s₀)
    (hnVu : nV u t₂ = saved) (hnVo : ∀ j ≠ u, nV j t₂ = nV j t)
    (ht₃ : t₃ = ⟨writePacked a.doneBase 1 w t₂.mem u.val 1, t₂.frontier⟩)
    (hpres : Inv t₃ ∧ (∀ i, oV i t₃ = oV i t₂) ∧ (∀ i, nV i t₃ = nV i t₂)) :
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀) := by
  have hdone₃ (i : Fin a.len) : readPacked a.doneBase 1 w t₃.mem i.val =
      if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val := by
    by_cases heq : i = u
    · subst heq
      simp [ht₃, readPacked_writePacked_self _ _ _ _ _ (by decide : 1 < 2 ^ 1)]
    · simp only [heq, ↓reduceIte, ht₃]
      rw [readPacked_writePacked_of_ne hw _ (Fin.val_ne_of_ne heq), hdone₂ i]
  refine ⟨hdone₃, fun i hi => ?_⟩
  rw [hpres.2.2 i]
  rw [hdone₃ i] at hi
  by_cases heq : i = u
  · subst heq
    rw [hnVu, hsaved]
  · simp only [heq, ↓reduceIte] at hi
    rw [hnVo i heq, hnV i hi]

private theorem openPath_write_done_post {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₂ : Memory.State}
    {Inv : Memory.State → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (ha : ValPermArraysValid w a nF pF s₀)
    (u : Fin a.len) (hvo : oV u t = oV u s₀)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hoV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hfwd : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hdone₂ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val)
    (hnVu : nV u t₂ = oV u t) (hnVo : ∀ j ≠ u, nV j t₂ = nV j t)
    (hoVo : ∀ j, nF u ≠ some j → oV j t₂ = oV j t)
    {t₃ : Memory.State} (ht₃ : t₃ = ⟨writePacked a.doneBase 1 w t₂.mem u.val 1, t₂.frontier⟩)
    (hpres : Inv t₃ ∧ (∀ i, oV i t₃ = oV i t₂) ∧ (∀ i, nV i t₃ = nV i t₂)) :
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 0 → oV i t₃ = oV i s₀) ∧
    (∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t₃.mem i.val = 1 → readPacked a.doneBase 1 w t₃.mem j.val = 1) := by
  obtain ⟨hdone₃, hnV₃⟩ := vp_done_write_post ha.w_pos hnV hdone₂ u hvo hnVu hnVo ht₃ hpres
  refine ⟨hdone₃, hnV₃, fun i hi => ?_, fun i j hij hi => ?_⟩
  · rw [hpres.2.1 i]
    rw [hdone₃ i] at hi
    have hne : i ≠ u := fun h => by simp [h] at hi
    simp only [hne, ↓reduceIte] at hi
    have hnf_ne : nF u ≠ some i := fun h => absurd (hsucc i h) (by omega)
    rw [hoVo i hnf_ne, hoV i hi]
  · rw [hdone₃ i] at hi
    rw [hdone₃ j]
    by_cases heqi : i = u
    · rw [heqi] at hij
      have hj := hsucc j hij
      by_cases heqj : j = u <;> simp [heqj, hj]
    · simp only [heqi, ↓reduceIte] at hi
      have hj := hfwd i j hij hi
      by_cases heqj : j = u <;> simp [heqj, hj]

private theorem vp_done_pres_of_disj {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₂ : Memory.State} {sR : Set ℕ}
    (ha : ValPermArraysValid w a nF pF s₀) (hdisj : Disjoint sR a.arrReg)
    (ht_fr : t.frontier = s₀.frontier) (hmod₂ : Memory.Modifies sR t t₂) :
    ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val := fun i =>
  readPacked_congr ha.w_pos (fun x hx => hmod₂.mem_eq_of_disjoint
    (Disjoint.mono_right (fun _ h => Or.inr h) hdisj)
    (ht_fr ▸ ha.arr_lt x (Or.inr (by simpa [ValPermArrays.doneReg, ha.doneWords_eq] using hx)))
    (by simpa [ValPermArrays.doneReg, ha.doneWords_eq] using hx)) i.isLt

private theorem vpReadPacked0 {w base N k idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N) (ha : base + packedWords N k w ≤ s.frontier) :
    Memory.FramedTriple w s (readPackedGenProg (((base, 0), k, w), idx)) 2 ∅
      fun r t' => r = readPacked base k w s.mem idx ∧ t' = s :=
  (framedTriple_readPackedGen hw hidx (by simpa only [Nat.add_zero] using ha)).mono le_rfl
    fun _ _ h => by simpa only [Nat.add_zero] using h

private theorem vpWritePacked0 {w base N k idx val : ℕ} {S : Set ℕ} {s : Memory.State}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hwf : Memory.WellFormed w s)
    (ha : base + packedWords N k w ≤ s.frontier)
    (hsub : Set.Ico base (base + packedWords N k w) ⊆ S) :
    Memory.FramedTriple w s (writePackedGenProg ((((base, 0), k, w), idx), val)) 4 S
      fun _ t' => True ∧
        t' = { mem := writePacked base k w s.mem idx val, frontier := s.frontier } :=
  (framedTriple_writePackedGen hw hkw hidx hwf (by simpa only [Nat.add_zero] using ha)
    (by simpa only [Nat.add_zero] using hsub)).mono le_rfl
    fun _ _ h => by simpa only [Nat.add_zero] using h

private theorem vp_writeDone_ft {w idx : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ s : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀) (hidx : idx < a.len)
    (hwf : Memory.WellFormed w s) (hd_fr : a.doneBase + a.doneWords ≤ s.frontier) :
    Memory.FramedTriple w s (writePackedGenProg ((((a.doneBase, 0), 1, w), idx), 1)) 4 a.doneReg
      fun _ t' => True ∧
        t' = { mem := writePacked a.doneBase 1 w s.mem idx 1, frontier := s.frontier } :=
  vpWritePacked0 ha.w_pos ha.w_pos hidx hwf (ha.doneWords_eq ▸ hd_fr)
    (fun _ hx => by simpa [ValPermArrays.doneReg, ha.doneWords_eq] using hx)

private theorem vp_mark_done_aux {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₂ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (ht_fr : t.frontier = s₀.frontier) (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t)
    (hmod₂ : Memory.Modifies sR t t₂) (ht₂fr : t₂.frontier = t.frontier)
    (hwt₂ : Memory.WellFormed w t₂) (hinv₂ : Inv t₂)
    (hd_fr : a.doneBase + a.doneWords ≤ t.frontier) (u : Fin a.len) :
    ∃ t₃ : Memory.State,
      (Memory.spec 0).clientState t₂
        (writePackedGenProg ((((a.doneBase, 0), 1, w), u.val), 1)) = t₃ ∧
      Memory.FramedTriple w t₂ (writePackedGenProg ((((a.doneBase, 0), 1, w), u.val), 1)) 4
        a.doneReg (fun _ t' => True ∧ t' = t₃) ∧
      (∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
        readPacked a.doneBase 1 w t.mem i.val) ∧
      Memory.WellFormed w t₃ ∧ t₃.frontier = t₂.frontier ∧
      (Inv t₃ ∧ (∀ i, oV i t₃ = oV i t₂) ∧ (∀ i, nV i t₃ = nV i t₂)) ∧
      Memory.Modifies (a.doneReg ∪ sR) s₀ t₃ ∧
      t₃ = ⟨writePacked a.doneBase 1 w t₂.mem u.val 1, t₂.frontier⟩ := by
  have hdone₂ := vp_done_pres_of_disj ha hs.disj_arr ht_fr hmod₂
  have hwd_done := vp_writeDone_ft ha u.isLt hwt₂ (ht₂fr ▸ hd_fr)
  obtain ⟨_, t₃, _, ht₃, hwd_eq, hmod_done, _, ht₃_eq⟩ := Memory.FramedTriple.exists_eq hwd_done
  have hwt₃ : Memory.WellFormed w t₃ := ht₃_eq ▸
    ⟨hwt₂.frontier_fits, writePacked_lt_two_pow ha.w_pos hwt₂.mem_fits _ _⟩
  have ht₃fr : t₃.frontier = t₂.frontier := by rw [ht₃_eq]
  have hpres := hs.done_pres t₂ t₃ hinv₂ hwt₃ ht₃fr hmod_done
  have hmod₀₃ : Memory.Modifies (a.doneReg ∪ sR) s₀ t₃ :=
    (hmod.trans (hmod₂.mono Set.subset_union_right)).trans (hmod_done.mono Set.subset_union_left)
  exact ⟨t₃, ht₃, hwd_eq.mono le_rfl fun _ _ h => ⟨True.intro, h.2⟩, hdone₂, hwt₃, ht₃fr, hpres,
    hmod₀₃, ht₃_eq⟩

private theorem vp_bind4 {α β γ δ ε : Type} (p1 : Memory.Prog α) (p2 : α → Memory.Prog β)
    (p3 : β → Memory.Prog γ) (p4 : γ → Memory.Prog δ) (p5 : δ → Memory.Prog ε) :
    (p1 >>= fun a => p2 a >>= fun b => p3 b >>= fun c => p4 c >>= p5) =
      ((p1 >>= fun a => p2 a >>= fun b => p3 b >>= p4) >>= p5) := by
  simp only [bind_assoc]

private theorem openPath_write_step {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (ht_fr : t.frontier = s₀.frontier) (hwt : Memory.WellFormed w t) (hinv : Inv t)
    (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hoV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hfwd : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem j.val = 1)
    (u : Fin a.len) (hu0 : readPacked a.doneBase 1 w t.mem u.val = 0)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1) :
    let prog : Memory.Prog ℕ := do
      let v ← rO (env, u.val)
      wN ((env, u.val), v)
      writePackedGenProg ((((a.doneBase, 0), (1, a.w)), u.val), 1)
      readPackedGenProg (((a.prevBase, 0), (a.ptrBits, a.w)), u.val)
    (rS w (env, u.val) t ∧
     let s₁ := (Memory.spec 0).clientState t (rO (env, u.val))
     let v := (Memory.spec 0).clientResult t (rO (env, u.val))
     let s₂ := (Memory.spec 0).clientState s₁ (wN ((env, u.val), v))
     wS w ((env, u.val), v) s₁ ∧
     a.doneBase + packedWords a.len 1 w ≤ s₂.frontier ∧
     a.prevBase + packedWords a.len a.ptrBits w ≤ s₂.frontier) ∧
    Memory.FramedTriple w t prog (cR + cW + 6) (a.doneReg ∪ sR) fun pv t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧ Inv t' ∧
      Memory.Modifies (a.doneReg ∪ sR) s₀ t' ∧
      pv = (pF u).elim 0 (·.val + 1) ∧
      (∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val =
        if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
      (∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 1 → nV i t' = oV i s₀) ∧
      (∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 0 → oV i t' = oV i s₀) ∧
      (∀ i j : Fin a.len, nF i = some j →
        readPacked a.doneBase 1 w t'.mem i.val = 1 →
          readPacked a.doneBase 1 w t'.mem j.val = 1) := by
  have ⟨_, _, _, hp_fr, hd_fr⟩ := ha.of_modifies hs.disj_arr ht_fr hmod
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t u hinv hwt
  obtain ⟨r₁, t₁, hr₁, ht₁, hr_eq, _, hr_val, ht₁_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  have ht₁' : (Memory.spec 0).clientState t (rO (env, u.val)) = t := ht₁.trans ht₁_eq
  subst t₁
  have hvo : oV u t = oV u s₀ := hoV u hu0
  obtain ⟨hwS, hw_spec⟩ := hs.write_spec t u (oV u t) hinv hwt (hvo ▸ horig u)
  obtain ⟨r₂, t₂, _, ht₂, hw_eq, hmod₂, ⟨ht₂fr, hwt₂⟩, hinv₂, hnVu, hnVo, hoVo⟩ :=
    Memory.FramedTriple.exists_eq hw_spec
  have ht₂_fr₀ : t₂.frontier = s₀.frontier := ht₂fr.trans ht_fr
  obtain ⟨t₃, _, hwd_eq, hdone₂, hwt₃, ht₃fr, hpres, hmod₀₃, ht₃_eq⟩ :=
    vp_mark_done_aux ha hs ht_fr hmod hmod₂ ht₂fr hwt₂ hinv₂ hd_fr u
  have hrp_spec := (framedTriple_readPackedGen (base := a.prevBase) (offset := 0) (k := a.ptrBits)
    (s := t₃) (N := a.len) (idx := u.val) ha.w_pos u.isLt
    (ht₃fr ▸ ht₂fr ▸ by simpa only [Nat.add_zero] using hp_fr)).mono le_rfl
    fun r t' h => by simpa only [Nat.add_zero] using h
  have ⟨_, hp_enc₃, _, _, _⟩ := ha.of_modifies hs.disj_arr
    (show t₃.frontier = s₀.frontier from ht₃fr.trans ht₂_fr₀) hmod₀₃
  have hpost := openPath_write_done_post ha u hvo hnV hoV hfwd hsucc hdone₂ hnVu hnVo hoVo
    ht₃_eq hpres
  refine ⟨⟨hrS, ?_⟩, ?_⟩
  · rw [ht₁', hr₁, hr_val]
    dsimp only
    rw [ht₂, ht₂fr]
    exact ⟨hwS, ha.doneWords_eq ▸ hd_fr, hp_fr⟩
  rw [ha.w_eq]
  refine (hr_spec.call (c₂ := cW + 6) (Set.empty_subset _) fun r t' ⟨hr_r, ht'⟩ _ => ?_).mono
    (c' := cR + cW + 6) (by omega) fun _ _ h => h
  subst t'
  rw [hr_r]
  refine hw_eq.call (c₂ := 6) Set.subset_union_right fun _ t₂' ⟨_, ht₂'⟩ _ => ?_
  subst ht₂'
  refine (hwd_eq.weaken Set.subset_union_left fun _ _ h _ => h).call (c₂ := 2) subset_rfl
    fun _ t₃' ⟨_, ht₃'⟩ _ => ?_
  subst ht₃'
  refine hrp_spec.call (c₂ := 0) (Set.empty_subset _) fun pv t₄' ⟨hpv, ht₄'⟩ _ =>
    Memory.FramedTriple.pure (a := pv) ?_
  subst ht₄'
  exact ⟨ht₃fr.trans ht₂_fr₀, hwt₃, hpres.1, hmod₀₃, hpv.trans (hp_enc₃ u), hpost.1, hpost.2.1,
    hpost.2.2.1, hpost.2.2.2⟩

private theorem openPath_advance_openInv {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₃ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (hg : ValPermGraph a.len nF pF) (ha_w : 0 < w)
    (st : OpenPathState) (hguard : st.k < a.len) (u : Fin a.len)
    (hu0 : readPacked a.doneBase 1 w t.mem u.val = 0)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hbwd_u : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem j.val = 1 →
      readPacked a.doneBase 1 w t.mem i.val = 1 ∨ i = u)
    (hfwd_t : ∀ i : Fin a.len, nF i = some u →
      readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem u.val = 1)
    (hsinks_u : ∀ i : Fin a.len, nF i = none → i.val ≤ st.k → i ≠ u →
      readPacked a.doneBase 1 w t.mem i.val = 1)
    (ht₃fr : t₃.frontier = s₀.frontier) (hwt₃ : Memory.WellFormed w t₃) (hinv₃ : Inv t₃)
    (hmod₀₃ : Memory.Modifies (a.doneReg ∪ sR) s₀ t₃)
    (hpv : ℕ) (hpv_eq : hpv = (pF u).elim 0 (·.val + 1))
    (hdone₃ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val)
    (hnV₃ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀)
    (hoV₃ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 0 → oV i t₃ = oV i s₀)
    (hfwd₃ : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t₃.mem i.val = 1 → readPacked a.doneBase 1 w t₃.mem j.val = 1) :
    let st' : OpenPathState := if hpv = 0 then ⟨0, st.k + 1, 0⟩ else ⟨1, st.k, hpv - 1⟩
    OpenInv w a nF pF s₀ sR Inv oV nV st' t₃ ∧
    (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t₃.mem i.val)) <
      (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) := by
  have hsum_drop := undone_sum_drop_step ha_w u hu0 hdone₃
  by_cases hpv0 : (pF u).elim 0 (·.val + 1) = 0
  · simp only [hpv_eq, hpv0, ↓reduceIte]
    have hp_none : pF u = none := by cases h : pF u <;> simp_all
    refine ⟨⟨ht₃fr, hwt₃, hinv₃, hmod₀₃, Nat.zero_le 1, hguard, hnV₃, hoV₃, hfwd₃,
      fun i j hij hj => ?_, fun i hi hlt => ?_, fun h => by simp at h⟩, by omega⟩
    · rw [hdone₃ j] at hj
      rw [hdone₃ i]
      by_cases hju : j = u
      · cases hp_none ▸ (hg.next_iff_prev i u).mp (hju ▸ hij)
      · simp only [hju, ↓reduceIte] at hj
        rcases hbwd_u i j hij hj with hi1 | rfl
        · by_cases hiu : i = u <;> simp [hiu, hi1]
        · simp
    · rw [hdone₃ i]
      by_cases hiu : i = u
      · simp [hiu]
      · simp only [hiu, ↓reduceIte]
        exact hsinks_u i hi (Nat.lt_succ_iff.mp (by simpa [hpv_eq, hpv0] using hlt)) hiu
  · dsimp only
    simp only [hpv_eq, hpv0, ↓reduceIte]
    cases hp_eq : pF u with
    | none => simp [hp_eq] at hpv0
    | some prevFin =>
      have hn_prev : nF prevFin = some u := (hg.next_iff_prev prevFin u).mpr hp_eq
      have hprev_ne : prevFin ≠ u := fun h => absurd (hsucc u (h ▸ hn_prev)) (by omega)
      have hprev0 : readPacked a.doneBase 1 w t.mem prevFin.val = 0 := by
        have := readPacked_done_le_one a.doneBase w t.mem prevFin.val
        by_contra hne
        have := hfwd_t prevFin hn_prev (by omega)
        omega
      refine ⟨⟨ht₃fr, hwt₃, hinv₃, hmod₀₃, le_rfl, hguard.le, hnV₃, hoV₃, hfwd₃,
        fun i j hij hj => ?_, fun i hi hlt => ?_, fun _ => ?_⟩, by omega⟩
      · rw [hdone₃ j] at hj
        rw [hdone₃ i]
        by_cases hju : j = u
        · have := hg.next_inj (hju ▸ hij) hn_prev
          subst this
          right
          simp
        · simp only [hju, ↓reduceIte] at hj
          rcases hbwd_u i j hij hj with hi1 | rfl
          · by_cases hiu : i = u <;> simp [hiu, hi1]
          · simp
      · rw [hdone₃ i]
        by_cases hiu : i = u
        · simp [hiu]
        · simp only [hiu, ↓reduceIte]
          exact hsinks_u i hi (Nat.le_of_lt (by simpa [hpv_eq, hpv0] using hlt)) hiu
      · refine ⟨hguard, prevFin, by simp, by simp [hdone₃ prevFin, hprev_ne, hprev0],
          ⟨u, hn_prev, by simp [hdone₃ u]⟩, fun i hi hi_le => ?_⟩
        rw [hdone₃ i]
        by_cases hiu : i = u
        · simp [hiu]
        · simp only [hiu, ↓reduceIte]
          exact hsinks_u i hi (by simpa [hpv_eq, hpv0] using hi_le) hiu

private theorem vp_readDone_ft {w k : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀) (hk : k < a.len)
    (hd_fr : a.doneBase + a.doneWords ≤ t.frontier) :
    Memory.FramedTriple w t (readPackedGenProg (((a.doneBase, 0), 1, w), k)) 2 ∅
      fun r t' => r = readPacked a.doneBase 1 w t.mem k ∧ t' = t :=
  vpReadPacked0 ha.w_pos hk (ha.doneWords_eq ▸ hd_fr)

private theorem vp_readNext_ft {w k : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀) (hk : k < a.len)
    (hn_fr : a.nextBase + packedWords a.len a.ptrBits w ≤ t.frontier) :
    Memory.FramedTriple w t (readPackedGenProg (((a.nextBase, 0), a.ptrBits, w), k)) 2 ∅
      fun r t' => r = readPacked a.nextBase a.ptrBits w t.mem k ∧ t' = t :=
  vpReadPacked0 ha.w_pos hk hn_fr

private theorem openPath_finish {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {st : OpenPathState}
    (hsafe : openPathStepSafe rS wS rO wN w ((a, env), st) t)
    (hft : Memory.FramedTriple w t (openPathStepProg rO wN ((a, env), st)) (10 + cR + cW)
      (a.doneReg ∪ sR) fun st' t' => OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
        (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) <
          (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val))) :
    openPathStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (openPathStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (openPathStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))
    memoryCost (openPathStepProg rO wN ((a, env), st)) t ≤ 10 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) <
      (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) := by
  have ⟨hv_h, hc_le, hm_h, hp_h⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hsafe, hv_h, hc_le, hm_h, hp_h⟩

private theorem openPath_mode0_sink_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays}
    {env : Env} {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k = 0)
    (hnk : readPacked a.nextBase a.ptrBits w t.mem st.k = 0) :
    openPathStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (openPathStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (openPathStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))
    memoryCost (openPathStepProg rO wN ((a, env), st)) t ≤ 10 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧
    OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) <
      (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) := by
  have ⟨hn_enc, _, hn_fr, hp_fr, hd_fr⟩ := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  let kFin : Fin a.len := ⟨st.k, hguard⟩
  have hnk_none : nF kFin = none := by
    have hke := hn_enc kFin
    rw [show kFin.val = st.k from rfl, hnk] at hke
    cases h : nF kFin with
    | none => rfl
    | some j => simp [h] at hke
  have hw_res := openPath_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    hI.oV_undone hI.fwd kFin hdk (fun j hj => by cases hnk_none ▸ hj)
  have hd_t := vp_readDone_ft ha hguard hd_fr
  have hn_t := vp_readNext_ft ha hguard hn_fr
  refine openPath_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hd_fr, by
    rw [hm0, ite_eq_left rfl]
    exact ⟨hguard, hfit_len.of_le hguard, ha.doneWords_eq ▸ hd_fr,
      fun _ => ⟨hn_fr, fun _ => ⟨hw_res.1.1, hw_res.1.2⟩⟩⟩⟩ ?_
  unfold openPathStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, ha.w_eq]
  refine (hd_t.call (c₂ := cR + cW + 8) (Set.empty_subset _) fun dk td ⟨hdk', htd⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [htd, hdk', hdk, ite_eq_left rfl]
  refine (hn_t.call (c₂ := cR + cW + 6) (Set.empty_subset _) fun nk tn ⟨hnk', htn⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [htn, hnk', hnk, ite_eq_left rfl]
  dsimp only [kFin] at hw_res ⊢
  rw [ha.w_eq] at hw_res
  rw [vp_bind4]
  refine hw_res.2.call (c₂ := 0) subset_rfl fun r₃ t₃ h3 _ => ?_
  obtain ⟨ht₃fr, hwt₃, hinv₃, hmod₀₃, hpv, hdone₃, hnV₃, hoV₃, hfwd₃⟩ := h3
  have hres := openPath_advance_openInv hg ha.w_pos st hguard kFin hdk
    (fun j hj => by cases hnk_none ▸ hj)
    (fun i j hij hj => by
      rcases hI.bwd i j hij hj with hi1 | ⟨hm1, _⟩
      · exact Or.inl hi1
      · omega)
    (fun i hij hi => hI.fwd i kFin hij hi)
    (fun i hi hle hne => hI.sinks i hi (Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)))
    ht₃fr hwt₃ hinv₃ hmod₀₃ r₃ hpv hdone₃ hnV₃ hoV₃ hfwd₃
  dsimp only at hres
  split_ifs with hr3
  · exact Memory.FramedTriple.pure (by simpa [hr3] using hres)
  · exact Memory.FramedTriple.pure (by simpa [hr3] using hres)

private theorem openPath_mode0_skip_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays}
    {env : Env} {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hskip : readPacked a.doneBase 1 w t.mem st.k ≠ 0 ∨
      readPacked a.nextBase a.ptrBits w t.mem st.k ≠ 0) :
    openPathStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (openPathStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (openPathStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))
    memoryCost (openPathStepProg rO wN ((a, env), st)) t ≤ 10 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧
    OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) <
      (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) := by
  have ⟨hn_enc, _, hn_fr, _, hd_fr⟩ := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  have hd_t := vp_readDone_ft ha hguard hd_fr
  have hn_t := vp_readNext_ft ha hguard hn_fr
  refine openPath_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hd_fr, by
    rw [hm0, ite_eq_left rfl]
    refine ⟨hguard, hfit_len.of_le hguard, ha.doneWords_eq ▸ hd_fr, fun hdk => ?_⟩
    exact ⟨hn_fr, fun hnk => absurd hnk (hskip.resolve_left (not_not.mpr hdk))⟩⟩ ?_
  unfold openPathStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, ha.w_eq]
  refine (hd_t.call (c₂ := 4) (Set.empty_subset _) fun dk td ⟨hdk', htd⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [htd, hdk']
  by_cases hdk : readPacked a.doneBase 1 w t.mem st.k = 0
  · have hnk := hskip.resolve_left (not_not.mpr hdk)
    rw [ite_eq_left hdk]
    refine (hn_t.call (c₂ := 0) (Set.empty_subset _) fun nk tn ⟨hnk', htn⟩ _ => ?_).mono
      (by omega) fun _ _ h => h
    rw [htn, hnk', ite_eq_right hnk]
    refine .pure ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, Nat.zero_le 1, (by
      dsimp only
      omega),
      hI.nV_done, hI.oV_undone, hI.fwd,
      fun i j hij hj => Or.inl ((hI.bwd i j hij hj).resolve_right (by simp [hm0])),
      fun i hi hlt => ?_, fun h => by simp at h⟩, (by
        dsimp only
        omega)⟩
    by_cases hik : i.val = st.k
    · exfalso
      have := hn_enc i
      rw [hi, hik] at this
      exact hnk (by simpa [hi, hik] using this)
    · dsimp only at hlt
      exact hI.sinks i hi (by omega)
  · rw [ite_eq_right hdk]
    refine .pure ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, Nat.zero_le 1, (by
      dsimp only
      omega),
      hI.nV_done, hI.oV_undone, hI.fwd,
      fun i j hij hj => Or.inl ((hI.bwd i j hij hj).resolve_right (by simp [hm0])),
      fun i hi hlt => ?_, fun h => by simp at h⟩, (by
        dsimp only
        omega)⟩
    by_cases hik : i.val = st.k
    · have := readPacked_done_le_one a.doneBase w t.mem st.k
      rw [← hik] at hdk this
      omega
    · dsimp only at hlt
      exact hI.sinks i hi (by omega)

private theorem openPath_mode1_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) :
    openPathStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (openPathStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (openPathStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))
    memoryCost (openPathStepProg rO wN ((a, env), st)) t ≤ 10 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧
    OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) <
      (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) := by
  have ⟨_, _, _, hp_fr, hd_fr⟩ := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  obtain ⟨_, curFin, hcur_eq, hcur0, ⟨succ, hsucc_nF, hsucc_done⟩, hsinks_le⟩ := hI.mode1 hm1
  have hw_res := openPath_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    hI.oV_undone hI.fwd curFin hcur0
    (fun j hj => Option.some.inj (hsucc_nF.symm.trans hj) ▸ hsucc_done)
  refine openPath_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hd_fr, by
    rw [ite_eq_right hm0]
    exact ⟨hcur_eq ▸ curFin.isLt, hfit_len.of_le hguard, ha.doneWords_eq ▸ hd_fr,
      hcur_eq ▸ hw_res.1.1, hcur_eq ▸ hw_res.1.2⟩⟩ ?_
  unfold openPathStepProg
  dsimp only
  rw [pure_bind, ite_eq_right hm0, ← hcur_eq, ha.w_eq]
  dsimp only at hw_res
  rw [ha.w_eq] at hw_res
  rw [vp_bind4]
  refine (hw_res.2.call (c₂ := 0) subset_rfl fun r₃ t₃ h3 _ => ?_).mono
    (c' := 10 + cR + cW) (by omega) fun _ _ h => h
  obtain ⟨ht₃fr, hwt₃, hinv₃, hmod₀₃, hpv, hdone₃, hnV₃, hoV₃, hfwd₃⟩ := h3
  have hres := openPath_advance_openInv hg ha.w_pos st hguard curFin hcur0
    (fun j hj => Option.some.inj (hsucc_nF.symm.trans hj) ▸ hsucc_done)
    (fun i j hij hj => by
      rcases hI.bwd i j hij hj with hi1 | ⟨_, hic⟩
      · exact Or.inl hi1
      · exact Or.inr (Fin.ext (hic.trans hcur_eq.symm)))
    (fun i hij hi => hI.fwd i curFin hij hi)
    (fun i hi hle _ => hsinks_le i hi hle)
    ht₃fr hwt₃ hinv₃ hmod₀₃ r₃ hpv hdone₃ hnV₃ hoV₃ hfwd₃
  dsimp only at hres
  split_ifs with hr3
  · exact Memory.FramedTriple.pure (by simpa [hr3] using hres)
  · exact Memory.FramedTriple.pure (by simpa [hr3] using hres)

private theorem openPathStep_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) :
    openPathStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (openPathStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (openPathStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))
    memoryCost (openPathStepProg rO wN ((a, env), st)) t ≤ 10 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧
    OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) <
      (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) := by
  by_cases hm0 : st.mode = 0
  · by_cases hdk : readPacked a.doneBase 1 w t.mem st.k = 0
    · by_cases hnk : readPacked a.nextBase a.ptrBits w t.mem st.k = 0
      · exact openPath_mode0_sink_spec ha hg horig hs st t hI hguard hm0 hdk hnk
      · exact openPath_mode0_skip_spec ha hs st t hI hguard hm0 (Or.inr hnk)
    · exact openPath_mode0_skip_spec ha hs st t hI hguard hm0 (Or.inl hdk)
  · exact openPath_mode1_spec ha hg horig hs st t hI hguard hm0

/-! ## Pass 2: Cycle Resolution (`cycleStepProg`) -/

private structure CycleInv (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : CycleState) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  inv : Inv t
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t
  mode_le : st.mode ≤ 1
  k_le : st.k ≤ a.len
  sinks_done : ∀ i : Fin a.len, nF i = none → readPacked a.doneBase 1 w t.mem i.val = 1
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀
  oV_undone : ∀ i : Fin a.len, (st.mode = 1 → i.val ≠ st.pending) →
    readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀
  lt_k_done : ∀ i : Fin a.len, i.val < st.k → readPacked a.doneBase 1 w t.mem i.val = 1
  mode0 : st.mode = 0 → ∀ i j : Fin a.len, nF i = some j →
    (readPacked a.doneBase 1 w t.mem i.val = 1 ↔ readPacked a.doneBase 1 w t.mem j.val = 1)
  mode1 : st.mode = 1 → st.k < a.len ∧ ∃ startFin pendingFin curFin : Fin a.len,
    startFin.val = st.start ∧ startFin.val = st.k ∧ pendingFin.val = st.pending ∧
    curFin.val = st.cur ∧ readPacked a.doneBase 1 w t.mem pendingFin.val = 0 ∧
    nF pendingFin = some curFin ∧ st.saved = oV pendingFin s₀ ∧
    (startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1) ∧
    (∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))

private theorem cycle_write_done_post {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₂ : Memory.State}
    {Inv : Memory.State → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (ha : ValPermArraysValid w a nF pF s₀)
    (pending cur : Fin a.len) (hnc : nF pending = some cur) (saved : ℕ)
    (hsaved : saved = oV pending s₀)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hoV : ∀ i : Fin a.len, i ≠ pending →
      readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hdone₂ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val)
    (hnVp : nV pending t₂ = saved) (hnVo : ∀ j ≠ pending, nV j t₂ = nV j t)
    (hoVo : ∀ j, nF pending ≠ some j → oV j t₂ = oV j t)
    {t₃ : Memory.State} (ht₃ : t₃ = ⟨writePacked a.doneBase 1 w t₂.mem pending.val 1, t₂.frontier⟩)
    (hpres : Inv t₃ ∧ (∀ i, oV i t₃ = oV i t₂) ∧ (∀ i, nV i t₃ = nV i t₂)) :
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = pending then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀) ∧
    (∀ i : Fin a.len, i ≠ cur →
      readPacked a.doneBase 1 w t₃.mem i.val = 0 → oV i t₃ = oV i s₀) := by
  obtain ⟨hdone₃, hnV₃⟩ := vp_done_write_post ha.w_pos hnV hdone₂ pending hsaved hnVp hnVo ht₃ hpres
  refine ⟨hdone₃, hnV₃, fun i hic hi => ?_⟩
  rw [hpres.2.1 i]
  rw [hdone₃ i] at hi
  have hne : i ≠ pending := fun h => by simp [h] at hi
  simp only [hne, ↓reduceIte] at hi
  rw [hoVo i (fun h => hic (Option.some.inj (hnc.symm.trans h)).symm), hoV i hne hi]

private theorem cycle_write_step {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (ht_fr : t.frontier = s₀.frontier) (hwt : Memory.WellFormed w t) (hinv : Inv t)
    (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (pending cur : Fin a.len)
    (hoV : ∀ i : Fin a.len, i ≠ pending →
      readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hnc : nF pending = some cur) (saved : ℕ) (hsaved : saved = oV pending s₀) :
    let prog : Memory.Prog Unit := do
      wN ((env, pending.val), saved)
      writePackedGenProg ((((a.doneBase, 0), (1, a.w)), pending.val), 1)
    (wS w ((env, pending.val), saved) t ∧
     let s₁ := (Memory.spec 0).clientState t (wN ((env, pending.val), saved))
     a.doneBase + packedWords a.len 1 w ≤ s₁.frontier ∧
     let s₂ := (Memory.spec 0).clientState s₁
       (writePackedGenProg ((((a.doneBase, 0), (1, a.w)), pending.val), 1))
     a.nextBase + packedWords a.len a.ptrBits w ≤ s₂.frontier) ∧
    Memory.FramedTriple w t prog (cW + 4) (a.doneReg ∪ sR) fun _ t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧ Inv t' ∧
      Memory.Modifies (a.doneReg ∪ sR) s₀ t' ∧
      (∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val =
        if i = pending then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
      (∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 1 → nV i t' = oV i s₀) ∧
      (∀ i : Fin a.len, i ≠ cur →
        readPacked a.doneBase 1 w t'.mem i.val = 0 → oV i t' = oV i s₀) := by
  have ⟨_, _, hn_fr, _, hd_fr⟩ := ha.of_modifies hs.disj_arr ht_fr hmod
  obtain ⟨hwS, hw_spec⟩ := hs.write_spec t pending saved hinv hwt (hsaved ▸ horig pending)
  obtain ⟨r₂, t₂, _, ht₂, hw_eq, hmod₂, ⟨ht₂fr, hwt₂⟩, hinv₂, hnVp, hnVo, hoVo⟩ :=
    Memory.FramedTriple.exists_eq hw_spec
  have ht₂_fr₀ : t₂.frontier = s₀.frontier := ht₂fr.trans ht_fr
  obtain ⟨t₃, ht₃, hwd_eq, hdone₂, hwt₃, ht₃fr, hpres, hmod₀₃, ht₃_eq⟩ :=
    vp_mark_done_aux ha hs ht_fr hmod hmod₂ ht₂fr hwt₂ hinv₂ hd_fr pending
  have hpost := cycle_write_done_post ha pending cur hnc saved hsaved hnV hoV hdone₂ hnVp hnVo
    hoVo ht₃_eq hpres
  refine ⟨⟨hwS, ht₂ ▸ ht₂fr ▸ ha.doneWords_eq ▸ hd_fr, ?_⟩, ?_⟩
  · dsimp only
    rw [ht₂, ha.w_eq, ht₃, ht₃fr, ht₂fr]
    exact hn_fr
  rw [ha.w_eq]
  refine (hw_eq.call (c₂ := 4) Set.subset_union_right fun _ t₂' ⟨_, ht₂'⟩ _ => ?_).mono
    (c' := cW + 4) (by omega) fun _ _ h => h
  subst ht₂'
  refine (hwd_eq.weaken Set.subset_union_left fun _ _ h _ => h).call (c₂ := 0) subset_rfl
    fun _ t₃' ⟨_, ht₃'⟩ _ => Memory.FramedTriple.pure (a := ()) ?_
  subst ht₃'
  exact ⟨ht₃fr.trans ht₂_fr₀, hwt₃, hpres.1, hmod₀₃, hpost⟩

private theorem cycle_rank_pos {a : ValPermArrays} {w : ℕ} {mem : ℕ → ℕ} {st : CycleState}
    (p : Fin a.len) (hp0 : readPacked a.doneBase 1 w mem p.val = 0) :
    1 ≤ 2 * (a.len - st.k) + ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem i.val) := by
  have hterm : 1 ≤ ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem i.val) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hp0]
    omega
  omega

private theorem cycleStep_finish {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {st : CycleState}
    (hsafe : cycleStepSafe rS wS rO wN w ((a, env), st) t)
    (hft : Memory.FramedTriple w t (cycleStepProg rO wN ((a, env), st)) (8 + cR + cW)
      (a.doneReg ∪ sR) fun st' t' => CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
        2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
            (if st'.mode = 1 then 1 else 0) <
          2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
            (if st.mode = 1 then 1 else 0)) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) := by
  have ⟨hv_h, hc_le, hm_h, hp_h⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hsafe, hv_h, hc_le, hm_h, hp_h⟩

private theorem cycleStep_mode0_enter_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays}
    {env : Env} {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k = 0) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) := by
  have ⟨hn_enc, _, hn_fr, _, hd_fr⟩ := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  have hd_t := vp_readDone_ft ha hguard hd_fr
  let kFin : Fin a.len := ⟨st.k, hguard⟩
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t kFin hI.inv hI.wf
  have hn_t := vp_readNext_ft ha hguard hn_fr
  have hnk_some : ∃ curFin, nF kFin = some curFin := by
    cases h : nF kFin with
    | none => exact absurd (hI.sinks_done kFin h) (by simp [kFin, hdk])
    | some c => exact ⟨c, rfl⟩
  obtain ⟨curFin, hnc⟩ := hnk_some
  have hnx_val : readPacked a.nextBase a.ptrBits w t.mem st.k = curFin.val + 1 := by
    simpa [hnc] using hn_enc kFin
  obtain ⟨_, t₁r, _, ht₁r, _, _, _, ht₁r_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hd_fr, by
    rw [hm0, ite_eq_left rfl]
    exact ⟨hguard, hfit_len.of_le hguard, ha.doneWords_eq ▸ hd_fr,
      fun _ => ⟨hrS, ht₁r ▸ ht₁r_eq ▸ hn_fr⟩⟩⟩ ?_
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, ha.w_eq]
  refine (hd_t.call (c₂ := cR + 2) (Set.empty_subset _) fun dk td ⟨hdk', htd⟩ _ => ?_).mono
    (c' := 8 + cR + cW) (by omega) fun _ _ h => h
  rw [htd, hdk', hdk, ite_eq_left rfl]
  refine hr_spec.call (c₂ := 2) (Set.empty_subset _) fun sv ts ⟨hsv, hts⟩ _ => ?_
  rw [hts]
  refine hn_t.call (c₂ := 0) (Set.empty_subset _) fun nx tn ⟨hnx', htn⟩ _ => ?_
  rw [htn, hnx', hnx_val, ite_eq_right (by omega), Nat.add_sub_cancel]
  refine .pure ?_
  simp only [ite_true]
  refine ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, le_rfl, hguard.le, hI.sinks_done, hI.nV_done,
    fun i h => hI.oV_undone i (fun hm1 => absurd hm0 (by omega)), hI.lt_k_done,
    fun h => by simp at h,
    fun _ => ⟨hguard, kFin, kFin, curFin, rfl, rfl, rfl, rfl, hdk, hnc,
      hsv.trans (hI.oV_undone kFin (fun hm1 => absurd hm0 (by omega)) hdk),
      fun h => absurd rfl h,
      fun i j hij => ⟨fun hi => Or.inr ((hI.mode0 hm0 i j hij).mp hi),
        fun hj => Or.inr ((hI.mode0 hm0 i j hij).mpr hj)⟩⟩⟩,
    Nat.sub_lt (by omega) Nat.one_pos⟩

private theorem cycleStep_mode0_skip_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k ≠ 0) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) := by
  have ⟨_, _, _, _, hd_fr⟩ := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  have hd_t := vp_readDone_ft ha hguard hd_fr
  have hdk1 : readPacked a.doneBase 1 w t.mem st.k = 1 := by
    have := readPacked_done_le_one a.doneBase w t.mem st.k
    omega
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hd_fr, by
    rw [hm0, ite_eq_left rfl]
    exact ⟨hguard, hfit_len.of_le hguard, ha.doneWords_eq ▸ hd_fr, fun h => absurd h hdk⟩⟩ ?_
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, ha.w_eq]
  refine (hd_t.call (c₂ := 0) (Set.empty_subset _) fun dk td ⟨hdk', htd⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [htd, hdk', ite_eq_right hdk]
  refine .pure ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, Nat.zero_le 1, (by
    dsimp only
    omega),
    hI.sinks_done, hI.nV_done, fun i _ hi0 => hI.oV_undone i (fun _ => by omega) hi0,
    fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hI.lt_k_done i hlt
      · rw [heq]
        exact hdk1,
    fun _ => hI.mode0 hm0, fun h => by simp at h⟩, (by
      dsimp only
      rw [show (if 0 = 1 then 1 else 0) = 0 from rfl]
      omega)⟩

private theorem cycleStep_mode0_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) :=
  if hdk : readPacked a.doneBase 1 w t.mem st.k = 0 then
    cycleStep_mode0_enter_spec ha hs st t hI hguard hm0 hdk
  else
    cycleStep_mode0_skip_spec ha hs st t hI hguard hm0 hdk

private theorem cycleStep_mode1_close_inv {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₃ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (hg : ValPermGraph a.len nF pF) (ha_w : 0 < w)
    (st : CycleState) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len)
    {startFin pendingFin curFin : Fin a.len} (hstk_eq : startFin.val = st.k)
    (hpend0 : readPacked a.doneBase 1 w t.mem pendingFin.val = 0)
    (hnc : nF pendingFin = some curFin) (hcs : curFin = startFin)
    (hsp : startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1)
    (hcl : ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))
    (ht₃fr : t₃.frontier = s₀.frontier) (hwt₃ : Memory.WellFormed w t₃) (hinv₃ : Inv t₃)
    (hmod₀₃ : Memory.Modifies (a.doneReg ∪ sR) s₀ t₃)
    (hdone₃ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = pendingFin then 1 else readPacked a.doneBase 1 w t.mem i.val)
    (hnV₃ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀)
    (hoV₃ : ∀ i : Fin a.len, i ≠ curFin →
      readPacked a.doneBase 1 w t₃.mem i.val = 0 → oV i t₃ = oV i s₀) :
    CycleInv w a nF pF s₀ sR Inv oV nV ⟨0, st.k + 1, 0, 0, 0, 0⟩ t₃ ∧
    2 * (a.len - (st.k + 1)) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t₃.mem i.val)) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) - 1 := by
  have hsum_drop := undone_sum_drop_step ha_w pendingFin hpend0 hdone₃
  have hstart_done : readPacked a.doneBase 1 w t₃.mem startFin.val = 1 := by
    rw [hdone₃ startFin]
    by_cases hsp_eq : startFin = pendingFin <;> simp [hsp_eq, hsp]
  have hpos := cycle_rank_pos (st := st) pendingFin hpend0
  refine ⟨⟨ht₃fr, hwt₃, hinv₃, hmod₀₃, Nat.zero_le 1, (by
      dsimp only
      omega), fun i hi => by
      rw [hdone₃ i]
      have := hI.sinks_done i hi
      by_cases hip : i = pendingFin <;> simp [hip, this],
    hnV₃, fun i _ hi0 =>
      hoV₃ i (fun h => by simp [h, hcs, hstart_done] at hi0) hi0,
    fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [hdone₃ i]
        have := hI.lt_k_done i hlt
        by_cases hip : i = pendingFin <;> simp [hip, this]
      · have : i = startFin := Fin.ext (heq.trans hstk_eq.symm)
        subst this
        exact hstart_done,
    fun _ i j hij => ?_, fun h => by simp at h⟩, by omega⟩
  rw [hdone₃ i, hdone₃ j]
  constructor
  · intro hi
    by_cases hip : i = pendingFin
    · rw [hip] at hij
      rw [hnc] at hij
      cases hij
      rw [← hdone₃ curFin, hcs]
      exact hstart_done
    · simp only [hip, ↓reduceIte] at hi
      rcases (hcl i j hij).1 hi with rfl | hj1
      · simp
      · by_cases hjp : j = pendingFin <;> simp [hjp, hj1]
  · intro hj
    by_cases hjp : j = pendingFin
    · rw [hjp] at hij
      by_cases hsp_eq : startFin = pendingFin
      · have hnp : nF pendingFin = some pendingFin := by rw [hnc, hcs, hsp_eq]
        have : i = pendingFin := hg.next_inj hij hnp
        simp [this]
      · obtain ⟨_, p, hnp, hp1⟩ := hsp hsp_eq
        have := hg.next_inj hij hnp
        rw [this]
        by_cases hip : p = pendingFin <;> simp [hip, hp1]
    · simp only [hjp, ↓reduceIte] at hj
      rcases (hcl i j hij).2 hj with rfl | hi1
      · have := hg.next_inj hij (hcs ▸ hnc)
        rw [this]
        simp
      · by_cases hip : i = pendingFin <;> simp [hip, hi1]

private theorem cycleStep_mode1_close_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays}
    {env : Env} {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) (hcs_val : st.cur = st.start) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) := by
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  obtain ⟨_, startFin, pendingFin, curFin, hst_eq, hstk_eq, hpe_eq, hcu_eq, hpend0, hnc, hsaved,
    hsp, hcl⟩ := hI.mode1 hm1
  have hcs : curFin = startFin := Fin.ext (hcu_eq.trans (hcs_val.trans hst_eq.symm))
  have ⟨_, _, _, _, hd_fr⟩ := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hw_res := cycle_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    (pending := pendingFin) (cur := curFin)
    (fun i hne => hI.oV_undone i (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hne))
    hnc st.saved hsaved
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hd_fr, by
    rw [ite_eq_right hm0]
    refine ⟨hfit_len.of_le hguard, hpe_eq ▸ pendingFin.isLt, ?_⟩
    rw [ite_eq_left hcs_val, ← hpe_eq]
    exact ⟨hw_res.1.1, hw_res.1.2.1⟩⟩ ?_
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, ite_eq_right hm0, ite_eq_left hcs_val, ← hpe_eq, ha.w_eq]
  dsimp only at hw_res
  rw [ha.w_eq] at hw_res
  rw [← bind_assoc]
  refine (hw_res.2.call (c₂ := 0) subset_rfl fun _ t₃ h3 _ => ?_).mono
    (c' := 8 + cR + cW) (by omega) fun _ _ h => h
  obtain ⟨ht₃fr, hwt₃, hinv₃, hmod₀₃, hdone₃, hnV₃, hoV₃⟩ := h3
  exact .pure (by
    simpa [hm1] using cycleStep_mode1_close_inv hg ha.w_pos st hI hguard hstk_eq hpend0 hnc
      hcs hsp hcl ht₃fr hwt₃ hinv₃ hmod₀₃ hdone₃ hnV₃ hoV₃)

private theorem cycleStep_mode1_step_inv {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t' : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (hg : ValPermGraph a.len nF pF) (ha_w : 0 < w)
    (st : CycleState) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len)
    {startFin pendingFin curFin nxtFin : Fin a.len}
    (hst_eq : startFin.val = st.start) (hstk_eq : startFin.val = st.k)
    (hpend0 : readPacked a.doneBase 1 w t.mem pendingFin.val = 0)
    (hcur0 : readPacked a.doneBase 1 w t.mem curFin.val = 0)
    (hnc : nF pendingFin = some curFin) (hnn : nF curFin = some nxtFin)
    (hcur_ne_pend : curFin ≠ pendingFin) (hcur_oV : oV curFin t = oV curFin s₀)
    (hsp : startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1)
    (hcl : ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))
    (ht'fr : t'.frontier = s₀.frontier) (hwt' : Memory.WellFormed w t') (hinv' : Inv t')
    (hmod₀' : Memory.Modifies (a.doneReg ∪ sR) s₀ t')
    (hdone' : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val =
      if i = pendingFin then 1 else readPacked a.doneBase 1 w t.mem i.val)
    (hnV' : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 1 → nV i t' = oV i s₀)
    (hoV' : ∀ i : Fin a.len, i ≠ curFin →
      readPacked a.doneBase 1 w t'.mem i.val = 0 → oV i t' = oV i s₀) :
    CycleInv w a nF pF s₀ sR Inv oV nV ⟨1, st.k, st.start, curFin.val, nxtFin.val, oV curFin t⟩
      t' ∧
    2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) - 1 <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) - 1 := by
  have hsum_drop := undone_sum_drop_step ha_w pendingFin hpend0 hdone'
  have hpos := cycle_rank_pos (st := st) curFin hcur0
  have hstart_done' : readPacked a.doneBase 1 w t'.mem startFin.val = 1 := by
    rw [hdone' startFin]
    by_cases hsp_eq : startFin = pendingFin <;> simp [hsp_eq, hsp]
  refine ⟨⟨ht'fr, hwt', hinv', hmod₀', le_rfl, hguard.le,
    fun i hi => by
      rw [hdone' i]
      have := hI.sinks_done i hi
      by_cases hip : i = pendingFin <;> simp [hip, this],
    hnV', fun i hne hi0 => hoV' i (fun h => (hne rfl) (by simp [h])) hi0,
    fun i hi => by
      rw [hdone' i]
      have := hI.lt_k_done i hi
      by_cases hip : i = pendingFin <;> simp [hip, this],
    fun h => by simp at h, fun _ => ⟨hguard, startFin, curFin, nxtFin, hst_eq, hstk_eq, rfl,
      by simp, by simp [hdone' curFin, hcur_ne_pend, hcur0], hnn, hcur_oV,
      fun _ => ⟨hstart_done', pendingFin, hnc, by simp [hdone' pendingFin]⟩,
      fun i j hij => ?_⟩⟩, by omega⟩
  rw [hdone' i, hdone' j]
  constructor
  · intro hi
    by_cases hip : i = pendingFin
    · subst hip
      rw [hnc] at hij
      cases hij
      left
      rfl
    · simp only [hip, ↓reduceIte] at hi
      rcases (hcl i j hij).1 hi with rfl | hj1
      · simp
      · right
        by_cases hjp : j = pendingFin <;> simp [hjp, hj1]
  · intro hj
    by_cases hjp : j = pendingFin
    · rw [hjp]
      by_cases hsp_eq : startFin = pendingFin
      · rw [hsp_eq]
        left
        rfl
      · obtain ⟨_, p, hnp, hp1⟩ := hsp hsp_eq
        have := hg.next_inj (hjp ▸ hij) hnp
        rw [this]
        right
        by_cases hip : p = pendingFin <;> simp [hip, hp1]
    · simp only [hjp, ↓reduceIte] at hj
      rcases (hcl i j hij).2 hj with rfl | hi1
      · left
        rfl
      · right
        by_cases hip : i = pendingFin <;> simp [hip, hi1]

private theorem cycleStep_mode1_step_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays}
    {env : Env} {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) (hcs_val : st.cur ≠ st.start) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) := by
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  obtain ⟨_, startFin, pendingFin, curFin, hst_eq, hstk_eq, hpe_eq, hcu_eq, hpend0, hnc, hsaved,
    hsp, hcl⟩ := hI.mode1 hm1
  have hcs : curFin ≠ startFin := fun h => hcs_val (hcu_eq ▸ hst_eq ▸ congrArg Fin.val h)
  have ⟨_, _, hn_fr, _, hd_fr⟩ := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hcur0 : readPacked a.doneBase 1 w t.mem curFin.val = 0 := by
    by_contra hne
    have := readPacked_done_le_one a.doneBase w t.mem curFin.val
    rcases (hcl pendingFin curFin hnc).2 (by omega) with heq | hp1 <;> [exact hcs heq; omega]
  have hcur_ne_pend : curFin ≠ pendingFin := fun hcp => by
    obtain ⟨_, p, hnp, hp1⟩ := hsp (fun h => hcs (hcp ▸ h.symm))
    have := hg.next_inj hnc (hcp ▸ hnp)
    subst this
    omega
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t curFin hI.inv hI.wf
  obtain ⟨r₁, t₁, hr₁, ht₁, hr_eq, _, hr_val, ht₁_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  have ht₁' : (Memory.spec 0).clientState t (rO (env, curFin.val)) = t := ht₁.trans ht₁_eq
  subst t₁
  have hcur_oV : oV curFin t = oV curFin s₀ :=
    hI.oV_undone curFin (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hcur_ne_pend) hcur0
  have hw_res := cycle_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    (pending := pendingFin) (cur := curFin)
    (fun i hne => hI.oV_undone i (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hne))
    hnc st.saved hsaved
  obtain ⟨nxtFin, hnn⟩ : ∃ nxtFin, nF curFin = some nxtFin := by
    cases h : nF curFin with
    | none => exact absurd (hI.sinks_done curFin h) (by omega)
    | some c => exact ⟨c, rfl⟩
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hd_fr, by
    rw [ite_eq_right hm0]
    refine ⟨hfit_len.of_le hguard, hpe_eq ▸ pendingFin.isLt, ?_⟩
    rw [ite_eq_right hcs_val, ← hcu_eq, ← hpe_eq, ht₁']
    exact ⟨curFin.isLt, hrS, hw_res.1.1, hw_res.1.2.1, ha.w_eq ▸ hw_res.1.2.2⟩⟩ ?_
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, ite_eq_right hm0, ite_eq_right hcs_val, ← hcu_eq, ← hpe_eq, ha.w_eq]
  refine (hr_spec.call (c₂ := cW + 6) (Set.empty_subset _) fun r tr ⟨hr_eq', htr⟩ _ => ?_).mono
    (c' := 8 + cR + cW) (by omega) fun _ _ h => h
  rw [hr_eq', htr]
  dsimp only at hw_res
  rw [ha.w_eq] at hw_res
  rw [← bind_assoc]
  refine (hw_res.2.call (c₂ := 2) subset_rfl
    fun _ t' ⟨ht'fr, hwt', hinv', hmod₀', hdone', hnV', hoV'⟩ _ => ?_).mono
    (c' := cW + 6) (by omega) fun _ _ h => h
  have ⟨hn_enc', _, _, _, _⟩ := ha.of_modifies hs.disj_arr ht'fr hmod₀'
  have hr_nx := vpReadPacked0 ha.w_pos curFin.isLt (ht'fr ▸ ha.bounds.1)
  refine hr_nx.call (c₂ := 0) (Set.empty_subset _) fun nx t'' ⟨hrnx, ht''⟩ _ => ?_
  rw [ht'', hrnx, (by simpa [hnn] using hn_enc' curFin :
    readPacked a.nextBase a.ptrBits w t'.mem curFin.val = nxtFin.val + 1),
    ite_eq_right (by omega), Nat.add_sub_cancel]
  exact .pure (by
    simpa [hm1] using (cycleStep_mode1_step_inv hg ha.w_pos st hI hguard hst_eq hstk_eq
      hpend0 hcur0 hnc hnn hcur_ne_pend hcur_oV hsp hcl ht'fr hwt' hinv' hmod₀' hdone' hnV' hoV'))

private theorem cycleStep_mode1_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) :=
  if hcs_val : st.cur = st.start then
    cycleStep_mode1_close_spec ha hg horig hs st t hI hguard hm0 hcs_val
  else
    cycleStep_mode1_step_spec ha hg horig hs st t hI hguard hm0 hcs_val

private theorem cycleStep_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) :
    cycleStepSafe rS wS rO wN w ((a, env), st) t ∧
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
    let st' := (Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st))
    let t' := (Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))
    memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
    Memory.Modifies (a.doneReg ∪ sR) t t' ∧ CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
    2 * (a.len - st'.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t'.mem i.val)) -
        (if st'.mode = 1 then 1 else 0) <
      2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
        (if st.mode = 1 then 1 else 0) :=
  if hm0 : st.mode = 0 then
    cycleStep_mode0_spec ha hs st t hI hguard hm0
  else
    cycleStep_mode1_spec ha hg horig hs st t hI hguard hm0

private theorem twoPass_openPhase_spec {w cR cW : ℕ} {s₀ s₁ : Memory.State}
    {Env : Type} {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)} {env : Env} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (hinv : Inv s₀) (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (hfr₁ : s₁.frontier = s₀.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : Memory.Modifies (Set.Ico a.doneBase (a.doneBase + a.doneWords)) s₀ s₁)
    (hzero₁ : ∀ k < a.doneWords, s₁.mem (a.doneBase + k) = 0) :
    let p_open := boundedWhile (fun d st => st.k < d.1.len) (openPathStepProg rO wN)
      (a, env) (2 * a.len) ⟨0, 0, 0⟩
    let s₂ := (Memory.spec 0).clientState s₁ p_open
    whileSafe (fun d st => st.k < d.1.len) (openPathStepProg rO wN)
      (openPathStepSafe rS wS rO wN) w (a, env) (2 * a.len) ⟨0, 0, 0⟩ s₁ ∧
    Memory.FramedTriple w s₁ p_open ((10 + cR + cW) * (2 * a.len)) (a.doneReg ∪ sR)
      (fun r t => r = (Memory.spec 0).clientResult s₁ p_open ∧ t = s₂) ∧
    CycleInv w a nF pF s₀ sR Inv oV nV ⟨0, 0, 0, 0, 0, 0⟩ s₂ := by
  have hdone_zero : ∀ i : Fin a.len, readPacked a.doneBase 1 w s₁.mem i.val = 0 := fun i => by
    have hlt := wordOffset_add_one_lt_packedWords (N := a.len) (k := 1) ha.w_pos i.isLt
    rw [← ha.doneWords_eq] at hlt
    exact readPacked_zero (hzero₁ _ (by omega)) (hzero₁ _ (by omega))
  have hpres₁ := hs.done_pres s₀ s₁ hinv hwf₁ hfr₁ (by simpa [ValPermArrays.doneReg] using hmod₁)
  have hopen_inv0 : OpenInv w a nF pF s₀ sR Inv oV nV ⟨0, 0, 0⟩ s₁ :=
    ⟨hfr₁, hwf₁, hpres₁.1,
      hmod₁.mono (fun x hx => Or.inl (by simpa [ValPermArrays.doneReg] using hx)),
      Nat.zero_le 1, Nat.zero_le _, (fun i hi => absurd hi (by simp [hdone_zero i])),
      fun i _ => hpres₁.2.1 i, (fun i _ _ hi => absurd hi (by simp [hdone_zero i])),
      (fun _ j _ hj => absurd hj (by simp [hdone_zero j])),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => by simp at h⟩
  let openRank (st : OpenPathState) (t : Memory.State) : ℕ :=
    (a.len - st.k) + ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)
  have hopen_rank0 : openRank ⟨0, 0, 0⟩ s₁ ≤ 2 * a.len := by
    have hsum : ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w s₁.mem i.val) = a.len := by
      simp [hdone_zero]
    dsimp only [openRank]
    omega
  obtain ⟨hsafe_open, hv_open, hstop_open, hI_open, hmod_open, hcost_open⟩ :=
    boundedWhile_potential_spec (fun d st => st.k < d.1.len)
      (openPathStepProg rO wN) (openPathStepSafe rS wS rO wN) w (a, env) (10 + cR + cW)
      (OpenInv w a nF pF s₀ sR Inv oV nV) openRank (fun _ _ => 0) (a.doneReg ∪ sR)
      (fun st t hI hr0 => by
        dsimp only [openRank] at hr0
        by_contra hlt
        have : st.k < a.len := hlt
        omega)
      (fun st t hI hguard => by
        obtain ⟨hs', hv', hc', hm', hI', hdrop⟩ := openPathStep_spec ha hg horig hs st t hI hguard
        exact ⟨hs', hv', by omega, hm', hI', hdrop⟩)
      (2 * a.len) ⟨0, 0, 0⟩ s₁ hopen_inv0 hopen_rank0
  set p_open := boundedWhile (fun d st => st.k < d.1.len) (openPathStepProg rO wN)
    (a, env) (2 * a.len) ⟨0, 0, 0⟩
  set st₂ := (Memory.spec 0).clientResult s₁ p_open
  set s₂ := (Memory.spec 0).clientState s₁ p_open
  have hk_open : st₂.k = a.len := by
    dsimp only at hstop_open
    have := hI_open.k_le
    omega
  have hm_open : st₂.mode = 0 := by
    by_contra hm
    have hm1 : st₂.mode = 1 := Nat.le_antisymm hI_open.mode_le (Nat.pos_of_ne_zero ‹_›)
    have := (hI_open.mode1 hm1).1
    omega
  refine ⟨hsafe_open, framedTriple_iff_realization.mpr ⟨hv_open, ?_, hmod_open, rfl, rfl⟩,
    ⟨hI_open.fr, hI_open.wf, hI_open.inv, hI_open.mod, Nat.zero_le 1, Nat.zero_le _,
      fun i hi => hI_open.sinks i hi (by
        rw [hk_open]
        exact i.isLt), hI_open.nV_done,
      fun i _ hi0 => hI_open.oV_undone i hi0, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ i j hij => ⟨fun hi => hI_open.fwd i j hij hi, fun hj => by
        rcases hI_open.bwd i j hij hj with hi1 | ⟨hm1, _⟩ <;> [exact hi1; omega]⟩,
      fun h => by simp at h⟩⟩
  calc memoryCost p_open s₁ ≤ (10 + cR + cW) * openRank ⟨0, 0, 0⟩ s₁ := by
        simpa only [Nat.add_zero, Nat.zero_add] using hcost_open
    _ ≤ (10 + cR + cW) * (2 * a.len) := Nat.mul_le_mul_left _ hopen_rank0

private theorem twoPass_cycPhase_spec {w cR cW : ℕ} {s₀ s₂ : Memory.State}
    {Env : Type} {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)} {env : Env} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (hcyc_inv0 : CycleInv w a nF pF s₀ sR Inv oV nV ⟨0, 0, 0, 0, 0, 0⟩ s₂) :
    let p_cyc := boundedWhile (fun d st => st.k < d.1.len) (cycleStepProg rO wN)
      (a, env) (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩
    whileSafe (fun d st => st.k < d.1.len) (cycleStepProg rO wN)
      (cycleStepSafe rS wS rO wN) w (a, env) (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂ ∧
    Memory.FramedTriple w s₂ p_cyc ((8 + cR + cW) * (3 * a.len)) (a.doneReg ∪ sR)
      fun _ t => (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧ Inv t ∧
        ∀ i, nV i t = oV i s₀ := by
  let cycRank (st : CycleState) (t : Memory.State) : ℕ :=
    2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
      (if st.mode = 1 then 1 else 0)
  have hcyc_rank0 : cycRank ⟨0, 0, 0, 0, 0, 0⟩ s₂ ≤ 3 * a.len := by
    have hsum : ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w s₂.mem i.val) ≤ a.len :=
      (Finset.sum_le_sum fun i _ => Nat.sub_le _ _).trans (by simp)
    dsimp only [cycRank]
    omega
  obtain ⟨hsafe_cyc, hv_cyc, hstop_cyc, hI_cyc, hmod_cyc, hcost_cyc⟩ :=
    boundedWhile_potential_spec (fun d st => st.k < d.1.len)
      (cycleStepProg rO wN) (cycleStepSafe rS wS rO wN) w (a, env) (8 + cR + cW)
      (CycleInv w a nF pF s₀ sR Inv oV nV) cycRank (fun _ _ => 0) (a.doneReg ∪ sR)
      (fun st t hI hr0 => by
        dsimp only [cycRank] at hr0
        have h_ite : (if st.mode = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        by_contra hlt
        dsimp only at hlt
        omega)
      (fun st t hI hguard => by
        obtain ⟨hs', hv', hc', hm', hI', hdrop⟩ := cycleStep_spec ha hg horig hs st t hI hguard
        exact ⟨hs', hv', by omega, hm', hI', hdrop⟩)
      (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂ hcyc_inv0 hcyc_rank0
  set p_cyc := boundedWhile (fun d st => st.k < d.1.len) (cycleStepProg rO wN)
    (a, env) (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩
  have hk_cyc : ((Memory.spec 0).clientResult s₂ p_cyc).k = a.len := by
    dsimp only at hstop_cyc
    have := hI_cyc.k_le
    omega
  refine ⟨hsafe_cyc, framedTriple_iff_realization.mpr ⟨hv_cyc, ?_, hmod_cyc,
    ⟨hI_cyc.fr, hI_cyc.wf⟩, hI_cyc.inv,
    fun i => hI_cyc.nV_done i (hI_cyc.lt_k_done i (by
      rw [hk_cyc]
      exact i.isLt))⟩⟩
  calc memoryCost p_cyc s₂ ≤ (8 + cR + cW) * cycRank ⟨0, 0, 0, 0, 0, 0⟩ s₂ := by
        simpa only [Nat.add_zero, Nat.zero_add] using hcost_cyc
    _ ≤ (8 + cR + cW) * (3 * a.len) := Nat.mul_le_mul_left _ hcyc_rank0

/-- Framed correctness-and-cost triple for `twoPassValPermProg` and precondition witness. -/
theorem twoPassValPermProg_framedTriple {w cR cW : ℕ} {s₀ : Memory.State}
    {Env : Type} {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)}
    (hwf : Memory.WellFormed w s₀) (ha : ValPermArraysValid w a nF pF s₀)
    (hg : ValPermGraph a.len nF pF) {env : Env} {sR : Set ℕ} {Inv : Memory.State → Prop}
    {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (hinv : Inv s₀) (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW) :
    TwoPassValPermPre rO wN rS wS w (a, env) s₀ ∧
    Memory.FramedTriple w s₀ (twoPassValPermProg rO wN (a, env))
      (a.doneWords + 5 * a.len * (cR + cW) + 44 * a.len) (a.doneReg ∪ sR) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧ Inv t ∧
        ∀ i, nV i t = oV i s₀ := by
  have hbd := ha.bounds
  have hfit_len : Fits w a.len := ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)
  have hfit_dw : Fits w a.doneWords := hwf.frontier_fits.of_le (by omega)
  have hfill := fillConstProg_spec hwf (Nat.two_pow_pos w) hfit_dw hbd.2.2
  obtain ⟨r₁, s₁, hr₁, hs₁, hfill_eq, hmod₁, hfr₁, hwf₁, hzero₁⟩ :=
    Memory.FramedTriple.exists_eq hfill
  obtain ⟨hsafe_open, hft_open, hcyc_inv0⟩ :=
    twoPass_openPhase_spec ha hg hinv horig hs hfr₁ hwf₁ hmod₁ hzero₁
  obtain ⟨hsafe_cyc, hft_cyc⟩ := twoPass_cycPhase_spec ha hg horig hs hcyc_inv0
  refine ⟨⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, hfit_len, hbd.2.2,
    hs₁ ▸ hsafe_open, hs₁ ▸ hsafe_cyc⟩, ?_⟩
  unfold twoPassValPermProg
  dsimp only
  have hfill_ft : Memory.FramedTriple w s₀ (fillConstProg a.doneBase 0 a.doneWords)
      a.doneWords (a.doneReg ∪ sR) fun _ t => t = s₁ :=
    hfill_eq.weaken (fun x hx => Or.inl (by simpa [ValPermArrays.doneReg] using hx))
      fun _ t ⟨_, ht⟩ _ => ht
  refine (hfill_ft.call (c₂ := (10 + cR + cW) * (2 * a.len) + (8 + cR + cW) * (3 * a.len))
      subset_rfl fun _ t₁ ht₁ _ => ?_).mono (by nlinarith) fun _ _ h => h
  subst ht₁
  exact hft_open.call (c₂ := (8 + cR + cW) * (3 * a.len)) subset_rfl fun _ t₂ ⟨_, ht₂⟩ _ => by
    subst ht₂
    exact hft_cyc.call (c₂ := 0) subset_rfl fun _ t h _ => Memory.FramedTriple.pure (a := ()) h

/-! ## Realization of `twoPassValPermProg` -/

private theorem vp_unitZero :
    Realizes .exact (fun _ : Unit => (pure 0 : Memory.Prog ℕ)) WordEncoding.encode wordWords
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem vp_pureZero {δ : Type} {k : ℕ} (enc : δ ↪ (Fin k → ℕ)) :
    Realizes .exact (fun _ : δ => (pure 0 : Memory.Prog ℕ)) enc wordWords
      (fun _ _ _ => True) (fun _ _ => 0) :=
  vp_unitZero.reindex (fun _ => ()) enc (fun i => Fin.elim0 i) fun _ i => Fin.elim0 i

private theorem vp_seq₀ {B : Basis} {δ α β : Type} {k l lP : ℕ} {enc : δ ↪ (Fin k → ℕ)}
    {out : α ↪ (Fin l → ℕ)} {outP : β ↪ (Fin lP → ℕ)}
    {p : δ → Memory.Prog β} {q : δ → Memory.Prog α}
    {sP sQ : ℕ → δ → Memory.State → Prop}
    (hp : Realizes B p enc outP sP (fun _ _ => 0))
    (hq : Realizes B q enc out sQ (fun _ _ => 0)) :
    Realizes B (fun d => p d >>= fun _ => q d) enc out
      (fun w d s => sP w d s ∧ sQ w d ((Memory.spec 0).clientState s (p d))) (fun _ _ => 0) :=
  hp.bind₀ (hq.reindex Prod.fst (appendWords enc outP) (Fin.castAdd lP)
    (fun d i => (appendWords_castAdd enc outP d i).symm))

private theorem vp_branch₀ {B : Basis} {δ α : Type} {k l : ℕ} {enc : δ ↪ (Fin k → ℕ)}
    {out : α ↪ (Fin l → ℕ)} (i j : Fin k) {pos neg : δ → Memory.Prog α}
    {sPos sNeg : ℕ → δ → Memory.State → Prop}
    (hp : Realizes B pos enc out sPos (fun _ _ => 0))
    (hn : Realizes B neg enc out sNeg (fun _ _ => 0)) :
    Realizes B (fun d => if enc d i = enc d j then pos d else neg d) enc out
      (fun w d s => if enc d i = enc d j then sPos w d s else sNeg w d s) (fun _ _ => 0) :=
  Realizes.branch₀ (.eq i j) hp hn

private theorem openPathStep_cost_pos {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (x : (ValPermArrays × Env) × OpenPathState)
    (s : Memory.State) : 1 ≤ memoryCost (openPathStepProg rO wN x) s := by
  unfold openPathStepProg
  dsimp only
  rw [pure_bind]
  by_cases hm : x.2.mode = 0
  · simp only [hm, ite_true, memoryCost_bind', readPackedGenProg, memoryCost_readPackedProg]
    omega
  · simp only [hm, ite_false, memoryCost_bind', writePackedGenProg, memoryCost_writePackedProg]
    omega

private theorem cycleStep_cost_pos {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (x : (ValPermArrays × Env) × CycleState)
    (s : Memory.State) : 1 ≤ memoryCost (cycleStepProg rO wN x) s := by
  unfold cycleStepProg
  dsimp only
  rw [pure_bind]
  by_cases hm : x.2.mode = 0
  · simp only [hm, ite_true, memoryCost_bind', readPackedGenProg, memoryCost_readPackedProg]
    omega
  · by_cases hcs : x.2.cur = x.2.start
    · simp only [hm, hcs, ite_false, ite_true, memoryCost_bind', writePackedGenProg,
        memoryCost_writePackedProg]
      omega
    · simp only [hm, hcs, ite_false, memoryCost_bind', writePackedGenProg,
        memoryCost_writePackedProg]
      omega

private def vpIxA {kEnv l : ℕ} (i : Fin 7) : Fin (((7 + kEnv) + l) + 1) :=
  Fin.castAdd 1 (Fin.castAdd l (Fin.castAdd kEnv i))

private def vpIxE {kEnv l : ℕ} (i : Fin kEnv) : Fin (((7 + kEnv) + l) + 1) :=
  Fin.castAdd 1 (Fin.castAdd l (Fin.natAdd 7 i))

private def vpIxS {kEnv l : ℕ} (i : Fin l) : Fin (((7 + kEnv) + l) + 1) :=
  Fin.castAdd 1 (Fin.natAdd (7 + kEnv) i)

private def vpIxZ {kEnv l : ℕ} : Fin (((7 + kEnv) + l) + 1) :=
  Fin.natAdd ((7 + kEnv) + l) 0

private theorem vp_liftAS {Env St α : Type} {kEnv l m : ℕ} {encEnv : Env ↪ (Fin kEnv → ℕ)}
    {encSt : St ↪ (Fin l → ℕ)} {out : α ↪ (Fin m → ℕ)}
    {p : ValPermArrays × St → Memory.Prog α} {safe : ℕ → ValPermArrays × St → Memory.State → Prop}
    (hp : Realizes .exact p (appendWords encValPermArrays encSt) out safe (fun _ _ => 0)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × St) × ℕ => p (x.1.1.1, x.1.2))
      (appendWords (appendWords (appendWords encValPermArrays encEnv) encSt) wordWords) out
      (fun w x s => safe w (x.1.1.1, x.1.2) s) (fun _ _ => 0) :=
  hp.reindex (fun x : ((ValPermArrays × Env) × St) × ℕ => (x.1.1.1, x.1.2))
    (appendWords (appendWords (appendWords encValPermArrays encEnv) encSt) wordWords)
    (Fin.addCases vpIxA vpIxS) fun x => Fin.addCases
      (fun i => by simp [vpIxA, appendWords_castAdd])
      (fun i => by simp [vpIxS, appendWords_castAdd, appendWords_natAdd])

private theorem vp_liftAS1 {Env St α β : Type} {kEnv l m : ℕ} {encEnv : Env ↪ (Fin kEnv → ℕ)}
    {encSt : St ↪ (Fin l → ℕ)} {out : α ↪ (Fin m → ℕ)} {encB : β ↪ (Fin 1 → ℕ)}
    {p : ValPermArrays × St × β → Memory.Prog α}
    {safe : ℕ → ValPermArrays × St × β → Memory.State → Prop}
    (hp : Realizes .exact p (appendWords encValPermArrays (appendWords encSt encB)) out safe
      (fun _ _ => 0)) :
    Realizes .exact
      (fun x : (((ValPermArrays × Env) × St) × ℕ) × β => p (x.1.1.1.1, x.1.1.2, x.2))
      (appendWords (appendWords (appendWords (appendWords encValPermArrays encEnv) encSt) wordWords)
        encB) out
      (fun w x s => safe w (x.1.1.1.1, x.1.1.2, x.2) s) (fun _ _ => 0) :=
  hp.reindex (fun x : (((ValPermArrays × Env) × St) × ℕ) × β => (x.1.1.1.1, x.1.1.2, x.2))
    (appendWords (appendWords (appendWords (appendWords encValPermArrays encEnv) encSt) wordWords)
      encB)
    (Fin.addCases (fun i => Fin.castAdd 1 (vpIxA i))
      (Fin.addCases (fun i => Fin.castAdd 1 (vpIxS i)) (Fin.natAdd (((7 + kEnv) + l) + 1))))
    fun x => Fin.addCases
      (fun i => by simp [vpIxA, appendWords_castAdd])
      (Fin.addCases
        (fun i => by simp [vpIxS, appendWords_castAdd, appendWords_natAdd])
        (fun i => by simp [appendWords_natAdd]))

private theorem vp_liftR {Env δ : Type} {kEnv m : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {encD : δ ↪ (Fin m → ℕ)} {rO : Env × ℕ → Memory.Prog ℕ}
    {rS : ℕ → Env × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (envOf : δ → Env) (idxOf : δ → ℕ)
    (ixE : Fin kEnv → Fin m) (ixI : Fin m)
    (hE : ∀ d i, encEnv (envOf d) i = encD d (ixE i))
    (hI : ∀ d, idxOf d = encD d ixI) :
    Realizes .exact (fun d => rO (envOf d, idxOf d)) encD wordWords
      (fun w d s => rS w (envOf d, idxOf d) s) (fun _ _ => 0) :=
  hR.reindex (fun d => (envOf d, idxOf d)) encD
    (Fin.addCases ixE (fun _ => ixI))
    (fun d => Fin.addCases (fun i => by simp [hE]) (fun i => by
      have : i = 0 := Fin.eq_zero i
      subst this
      simp [hI, wordWords]))

private theorem vp_liftW {Env δ : Type} {kEnv m : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {encD : δ ↪ (Fin m → ℕ)} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0))
    (envOf : δ → Env) (idxOf valOf : δ → ℕ)
    (ixE : Fin kEnv → Fin m) (ixI ixV : Fin m)
    (hE : ∀ d i, encEnv (envOf d) i = encD d (ixE i))
    (hI : ∀ d, idxOf d = encD d ixI) (hV : ∀ d, valOf d = encD d ixV) :
    Realizes .exact (fun d => wN ((envOf d, idxOf d), valOf d)) encD WordEncoding.encode
      (fun w d s => wS w ((envOf d, idxOf d), valOf d) s) (fun _ _ => 0) :=
  hW.reindex (fun d => ((envOf d, idxOf d), valOf d)) encD
    (Fin.addCases (Fin.addCases ixE (fun _ => ixI)) (fun _ => ixV))
    (fun d => Fin.addCases
      (Fin.addCases (fun i => by simp [hE]) (fun i => by
        simp [Fin.eq_zero i, hI, wordWords]))
      (fun i => by simp [Fin.eq_zero i, hV, wordWords]))

private theorem open_rDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState =>
        readPackedGenProg (((x.1.doneBase, 0), (1, x.1.w)), x.2.k))
      (appendWords encValPermArrays encOpenPathState) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.k < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals
    rcases d with ⟨a, st⟩
    obtain ⟨hw, hw_pos, hk, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hk, hmem.frontier_fits.of_le hfr⟩

private theorem open_rNext_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState =>
        readPackedGenProg (((x.1.nextBase, 0), (x.1.ptrBits, x.1.w)), x.2.k))
      (appendWords encValPermArrays encOpenPathState) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2.k < x.1.len ∧
        x.1.nextBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨a, st⟩
  obtain ⟨hw, hw_pos, hpb, hk, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hk, hmem.frontier_fits.of_le hfr⟩

private theorem open_wDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState × ℕ =>
        writePackedGenProg ((((x.1.doneBase, 0), (1, x.1.w)), x.2.2), 1))
      (appendWords encValPermArrays (appendWords encOpenPathState wordWords)) WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.2 < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals
    rcases d with ⟨a, st, idx⟩
    obtain ⟨hw, hw_pos, hidx, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem open_rPrev_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState × ℕ =>
        readPackedGenProg (((x.1.prevBase, 0), (x.1.ptrBits, x.1.w)), x.2.2))
      (appendWords encValPermArrays (appendWords encOpenPathState wordWords)) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2.2 < x.1.len ∧
        x.1.prevBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨a, st, idx⟩
  obtain ⟨hw, hw_pos, hpb, hidx, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem open_pureStep_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState =>
        (pure ⟨0, x.2.k + 1, 0⟩ : Memory.Prog OpenPathState))
      (appendWords encValPermArrays encOpenPathState) encOpenPathState
      (fun w x _ => Fits w (x.2.k + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem open_pureBranch_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState × ℕ =>
        (pure ⟨1, x.2.1.k, x.2.2 - 1⟩ : Memory.Prog OpenPathState))
      (appendWords encValPermArrays (appendWords encOpenPathState wordWords)) encOpenPathState
      (fun w x _ => 0 < w ∧ 1 ≤ x.2.2) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw, h1⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw.ne' | exact h1

private theorem open_liftIdx_realizes {Env α : Type} {kEnv kα : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {encα : α ↪ (Fin kα → ℕ)} {f : ValPermArrays × OpenPathState × ℕ → Memory.Prog α}
    {P : ℕ → ValPermArrays × OpenPathState × ℕ → Memory.State → Prop}
    (hf : Realizes .exact f (appendWords encValPermArrays (appendWords encOpenPathState wordWords))
      encα P (fun _ _ => 0))
    (idxOf : OpenPathState → ℕ) (ixIdx : Fin 3)
    (hIdx : ∀ st : OpenPathState, idxOf st = encOpenPathState st ixIdx) :
    let enc1 := appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState)
      wordWords
    Realizes .exact
      (fun p : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ =>
        f (p.1.1.1.1, p.1.1.2, idxOf p.1.1.2))
      (appendWords enc1 wordWords) encα (fun w p s => P w (p.1.1.1.1, p.1.1.2, idxOf p.1.1.2) s)
      (fun _ _ => 0) :=
  (vp_liftAS1 (encEnv := encEnv) (encSt := encOpenPathState) (encB := wordWords) hf).reindex
    (fun p : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ => (p.1, idxOf p.1.1.2))
    (appendWords (appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState)
      wordWords) wordWords)
    (Fin.addCases (fun i => Fin.castAdd 1 i) (fun _ => Fin.castAdd 1 (vpIxS ixIdx)))
    (fun _ => Fin.addCases (fun _ => by simp [appendWords_castAdd])
      fun i => by simp [Fin.eq_zero i, vpIxS, hIdx, appendWords_castAdd, appendWords_natAdd])

private theorem open_writeSlot_tail_realizes {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ))
    (idxOf : OpenPathState → ℕ) (ixIdx : Fin 3)
    (hIdx : ∀ st : OpenPathState, idxOf st = encOpenPathState st ixIdx) :
    let enc1 := appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState)
      wordWords
    Realizes .exact
      (fun x : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ =>
        (do
          writePackedGenProg ((((x.1.1.1.1.doneBase, 0), (1, x.1.1.1.1.w)), idxOf x.1.1.2), 1)
          let pv ← readPackedGenProg
            (((x.1.1.1.1.prevBase, 0), (x.1.1.1.1.ptrBits, x.1.1.1.1.w)), idxOf x.1.1.2)
          if pv = x.1.2 then pure ⟨0, x.1.1.2.k + 1, 0⟩
          else pure ⟨1, x.1.1.2.k, pv - 1⟩))
      (appendWords enc1 wordWords) encOpenPathState
      (fun w p s => p.1.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.1.ptrBits ≤ w ∧
        Fits w (p.1.1.2.k + 1) ∧ idxOf p.1.1.2 < p.1.1.1.1.len ∧ p.1.2 = 0 ∧
        p.1.1.1.1.doneBase + packedWords p.1.1.1.1.len 1 w ≤ s.frontier ∧
        p.1.1.1.1.prevBase + packedWords p.1.1.1.1.len p.1.1.1.1.ptrBits w ≤ s.frontier)
      (fun _ _ => 0) := by
  let enc1 := appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState)
    wordWords
  let enc2 := appendWords enc1 wordWords
  have hwd := open_liftIdx_realizes encEnv open_wDone_realizes idxOf ixIdx hIdx
  have hrp := open_liftIdx_realizes encEnv open_rPrev_realizes idxOf ixIdx hIdx
  have hbr0 : Realizes .exact
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ =>
        (pure ⟨0, p.1.1.1.2.k + 1, 0⟩ : Memory.Prog OpenPathState))
      (appendWords enc2 wordWords) encOpenPathState
      (fun w p _ => Fits w (p.1.1.1.2.k + 1)) (fun _ _ => 0) :=
    open_pureStep_realizes.reindex
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ =>
        (p.1.1.1.1.1, p.1.1.1.2))
      (appendWords enc2 wordWords)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxA i)))
        (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxS i))))
      (fun _ => Fin.addCases
        (fun _ => by simp [enc2, enc1, vpIxA, appendWords, Fin.appendEquiv])
        (fun _ => by simp [enc2, enc1, vpIxS, appendWords, Fin.appendEquiv]))
  have hbr1 : Realizes .exact
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ =>
        (pure ⟨1, p.1.1.1.2.k, p.2 - 1⟩ : Memory.Prog OpenPathState))
      (appendWords enc2 wordWords) encOpenPathState
      (fun w p _ => 0 < w ∧ 1 ≤ p.2) (fun _ _ => 0) :=
    (vp_liftAS1 (encEnv := encEnv) open_pureBranch_realizes).reindex
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ => (p.1.1, p.2))
      (appendWords enc2 wordWords)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 i))
        (fun i => Fin.natAdd ((((7 + kEnv) + 3) + 1) + 1) i))
      (fun _ => Fin.addCases (fun _ => by simp [enc2, enc1, appendWords_castAdd])
        (fun _ => by simp [enc2, enc1, appendWords_natAdd]))
  have hif := vp_branch₀ (enc := appendWords enc2 wordWords)
    (Fin.natAdd ((((7 + kEnv) + 3) + 1) + 1) 0) (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ)) hbr0 hbr1
  have hstep4 := hrp.bind₀ hif
  have hstep3 := vp_seq₀ hwd hstep4
  have hww (n : ℕ) : wordWords n 0 = n := rfl
  refine (hstep3.congr fun x => by
    simp only [PFunctor.FreeM.bind_eq_bind, enc2, enc1, vpIxZ,
      appendWords_castAdd, appendWords_natAdd, hww]).consequence (fun w p s _ _ h => ?_)
    (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk1, hidx_lt, hz0, hd_fr, hp_fr⟩ := h
  simp only [enc2, enc1, vpIxZ, appendWords_castAdd, appendWords_natAdd, hww]
  exact ⟨⟨hw, hw_pos, hidx_lt, hd_fr⟩, ⟨hw, hw_pos, hpb, hidx_lt, hp_fr⟩,
    by split_ifs <;> [exact hk1; exact ⟨hw_pos, by omega⟩]⟩

private theorem open_writeSlot_realizes {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0))
    (idxOf : OpenPathState → ℕ) (ixIdx : Fin 3)
    (hIdx : ∀ st : OpenPathState, idxOf st = encOpenPathState st ixIdx) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ =>
        (do
          let v ← rO (x.1.1.2, idxOf x.1.2)
          wN ((x.1.1.2, idxOf x.1.2), v)
          writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), idxOf x.1.2), 1)
          let pv ← readPackedGenProg
            (((x.1.1.1.prevBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)), idxOf x.1.2)
          if pv = x.2 then pure ⟨0, x.1.2.k + 1, 0⟩ else pure ⟨1, x.1.2.k, pv - 1⟩))
      (appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState) wordWords)
      encOpenPathState
      (fun w x s => x.1.1.1.w = w ∧ 0 < w ∧ x.1.1.1.ptrBits ≤ w ∧ Fits w (x.1.2.k + 1) ∧
        idxOf x.1.2 < x.1.1.1.len ∧ x.2 = 0 ∧
        rS w (x.1.1.2, idxOf x.1.2) s ∧
        let v := (Memory.spec 0).clientResult s (rO (x.1.1.2, idxOf x.1.2))
        let s₁ := (Memory.spec 0).clientState s (rO (x.1.1.2, idxOf x.1.2))
        let s₂ := (Memory.spec 0).clientState s₁ (wN ((x.1.1.2, idxOf x.1.2), v))
        wS w ((x.1.1.2, idxOf x.1.2), v) s₁ ∧
        x.1.1.1.doneBase + packedWords x.1.1.1.len 1 w ≤ s₂.frontier ∧
        x.1.1.1.prevBase + packedWords x.1.1.1.len x.1.1.1.ptrBits w ≤ s₂.frontier)
      (fun _ _ => 0) := by
  let enc1 := appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState)
    wordWords
  have hr_o := vp_liftR encEnv (encD := enc1) hR (fun x => x.1.1.2) (fun x => idxOf x.1.2)
    vpIxE (vpIxS ixIdx) (fun x i => by simp [enc1, vpIxE, appendWords_castAdd, appendWords_natAdd])
    (fun x => by simp [enc1, vpIxS, hIdx, appendWords_castAdd, appendWords_natAdd])
  have hw_n := vp_liftW encEnv (encD := appendWords enc1 wordWords) hW
    (fun p => p.1.1.1.2) (fun p => idxOf p.1.1.2) (fun p => p.2)
    (fun i => Fin.castAdd 1 (vpIxE i)) (Fin.castAdd 1 (vpIxS ixIdx))
    (Fin.natAdd (((7 + kEnv) + 3) + 1) 0)
    (fun p i => by simp [enc1, vpIxE, appendWords_castAdd, appendWords_natAdd])
    (fun p => by simp [enc1, vpIxS, hIdx, appendWords_castAdd, appendWords_natAdd])
    (fun p => by simp [appendWords_natAdd])
  have htail := open_writeSlot_tail_realizes encEnv idxOf ixIdx hIdx
  have hstep2 := vp_seq₀ hw_n htail
  have hfull := hr_o.bind₀ hstep2
  refine hfull.consequence (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk1, hidx_lt, hx0, hrS, hwS, hd_fr, hp_fr⟩ := h
  exact ⟨hrS, hwS, hw, hw_pos, hpb, hk1, hidx_lt, hx0, hd_fr, hp_fr⟩

private theorem open_word_branch {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {p1 p2 : ((ValPermArrays × Env) × OpenPathState) × ℕ → Memory.Prog OpenPathState}
    {P1 P2 : ℕ → ((ValPermArrays × Env) × OpenPathState) × ℕ → Memory.State → Prop}
    (h1 : Realizes .exact p1
      (appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState) wordWords)
      encOpenPathState P1 (fun _ _ => 0))
    (h2 : Realizes .exact p2
      (appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState) wordWords)
      encOpenPathState P2 (fun _ _ => 0)) :
    let enc1 := appendWords (appendWords (appendWords encValPermArrays encEnv) encOpenPathState)
      wordWords
    Realizes .exact (fun q : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ =>
      if appendWords enc1 wordWords q (Fin.natAdd (((7 + kEnv) + 3) + 1) 0) =
          appendWords enc1 wordWords q (Fin.castAdd 1 vpIxZ)
      then p1 q.1 else p2 q.1)
      (appendWords enc1 wordWords) encOpenPathState
      (fun w q s =>
        if appendWords enc1 wordWords q (Fin.natAdd (((7 + kEnv) + 3) + 1) 0) =
            appendWords enc1 wordWords q (Fin.castAdd 1 vpIxZ)
        then P1 w q.1 s else P2 w q.1 s)
      (fun _ _ => 0) :=
  vp_branch₀ (enc := appendWords _ wordWords)
    (Fin.natAdd (((7 + kEnv) + 3) + 1) 0) (Fin.castAdd 1 vpIxZ)
    (h1.reindex Prod.fst _ (Fin.castAdd 1) (fun _ _ => by simp [appendWords_castAdd]))
    (h2.reindex Prod.fst _ (Fin.castAdd 1) (fun _ _ => by simp [appendWords_castAdd]))

private theorem open_mode0_realizes {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    let enc0 := appendWords (appendWords encValPermArrays encEnv) encOpenPathState
    let enc1 := appendWords enc0 wordWords
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ =>
        (do
          let dk ← readPackedGenProg (((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.k)
          if dk = x.2 then
            let nk ← readPackedGenProg
              (((x.1.1.1.nextBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)), x.1.2.k)
            if nk = x.2 then
              let v ← rO (x.1.1.2, x.1.2.k)
              wN ((x.1.1.2, x.1.2.k), v)
              writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.k), 1)
              let pv ← readPackedGenProg
                (((x.1.1.1.prevBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)), x.1.2.k)
              if pv = x.2 then pure ⟨0, x.1.2.k + 1, 0⟩ else pure ⟨1, x.1.2.k, pv - 1⟩
            else pure ⟨0, x.1.2.k + 1, 0⟩
          else pure ⟨0, x.1.2.k + 1, 0⟩))
      enc1 encOpenPathState
      (fun w x s => x.1.1.1.w = w ∧ 0 < w ∧ x.1.1.1.ptrBits ≤ w ∧ x.1.2.k < x.1.1.1.len ∧
        Fits w (x.1.2.k + 1) ∧ x.2 = 0 ∧
        x.1.1.1.doneBase + packedWords x.1.1.1.len 1 w ≤ s.frontier ∧
        (readPacked x.1.1.1.doneBase 1 w s.mem x.1.2.k = x.2 →
          x.1.1.1.nextBase + packedWords x.1.1.1.len x.1.1.1.ptrBits w ≤ s.frontier ∧
          (readPacked x.1.1.1.nextBase x.1.1.1.ptrBits w s.mem x.1.2.k = x.2 →
            rS w (x.1.1.2, x.1.2.k) s ∧
            let v := (Memory.spec 0).clientResult s (rO (x.1.1.2, x.1.2.k))
            let s₁ := (Memory.spec 0).clientState s (rO (x.1.1.2, x.1.2.k))
            let s₂ := (Memory.spec 0).clientState s₁ (wN ((x.1.1.2, x.1.2.k), v))
            wS w ((x.1.1.2, x.1.2.k), v) s₁ ∧
            x.1.1.1.doneBase + packedWords x.1.1.1.len 1 w ≤ s₂.frontier ∧
            x.1.1.1.prevBase + packedWords x.1.1.1.len x.1.1.1.ptrBits w ≤ s₂.frontier)))
      (fun _ _ => 0) := by
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encOpenPathState
  let enc1 := appendWords enc0 wordWords
  have hsink := open_writeSlot_realizes encEnv hR hW OpenPathState.k 1
    (fun st => by simp [encOpenPathState_coord_1])
  have hskip0 : Realizes .exact
      (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ =>
        (pure ⟨0, x.1.2.k + 1, 0⟩ : Memory.Prog OpenPathState))
      enc1 encOpenPathState (fun w x _ => Fits w (x.1.2.k + 1)) (fun _ _ => 0) :=
    vp_liftAS open_pureStep_realizes
  have hrNext := vp_liftAS (encEnv := encEnv) open_rNext_realizes
  have hnx_branch := open_word_branch encEnv hsink hskip0
  have hnx_seq := hrNext.bind₀ hnx_branch
  have hrDone := vp_liftAS (encEnv := encEnv) open_rDone_realizes
  have hd_branch := open_word_branch encEnv hnx_seq hskip0
  refine ((hrDone.bind₀ hd_branch).congr fun x => by
    dsimp only [enc1, enc0]
    simp only [PFunctor.FreeM.bind_eq_bind]
    have h1 (p : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) :
        (appendWords (appendWords (appendWords (appendWords encValPermArrays encEnv)
          encOpenPathState) wordWords) wordWords) p (Fin.natAdd (7 + kEnv + 3 + 1) 0) = p.2 := by
      simp [appendWords_natAdd]
    have h2 (p : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) :
        (appendWords (appendWords (appendWords (appendWords encValPermArrays encEnv)
          encOpenPathState) wordWords) wordWords) p (Fin.castAdd 1 vpIxZ) = p.1.2 := by
      simp [vpIxZ, appendWords_castAdd, appendWords_natAdd]
    simp only [h1, h2]).consequence (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk, hk1, hx0, hd_fr, hrest⟩ := h
  refine ⟨⟨hw, hw_pos, hk, hd_fr⟩, ?_⟩
  have hcs1 (b k n : ℕ) :
      (Memory.spec 0).clientState s (readPackedProg b 0 k w n) = s := rfl
  have hww (n : ℕ) : wordWords n 0 = n := rfl
  simp only [hw, readPackedGenProg, clientResult_readPackedProg, hcs1, hww, Nat.add_zero,
    vpIxZ, appendWords_castAdd, appendWords_natAdd]
  by_cases hdk : readPacked x.1.1.1.doneBase 1 w s.mem x.1.2.k = x.2
  · rw [ite_eq_left hdk]
    have ⟨hn_fr, hrest2⟩ := hrest hdk
    refine ⟨⟨trivial, hw_pos, hpb, hk, hn_fr⟩, ?_⟩
    by_cases hnk : readPacked x.1.1.1.nextBase x.1.1.1.ptrBits w s.mem x.1.2.k = x.2
    · rw [ite_eq_left hnk]
      have ⟨hrS, hwS, hd_fr2, hp_fr⟩ := hrest2 hnk
      exact ⟨trivial, hw_pos, hpb, hk1, hk, hx0, hrS, hwS, hd_fr2, hp_fr⟩
    · rw [ite_eq_right hnk]
      exact hk1
  · rw [ite_eq_right hdk]
    exact hk1

private theorem vp_mode0_ite {m : ℕ} {P0 P1 Q0 Q1 : Prop}
    (h0 : m = 0 → P0 → Q0) (h1 : m ≠ 0 → P1 → Q1)
    (h : if m = 0 then P0 else P1) : if m = 0 then Q0 else Q1 := by
  by_cases hm0 : m = 0
  · rw [ite_eq_left hm0] at h ⊢
    exact h0 hm0 h
  · rw [ite_eq_right hm0] at h ⊢
    exact h1 hm0 h

private theorem vp_pureZero_eval {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (x : (ValPermArrays × Env) × St) (s : Memory.State) :
    (Memory.spec 0).clientState s (pure 0) = s ∧
    (Memory.spec 0).clientResult s (pure 0) = 0 ∧
    appendWords (appendWords (appendWords encValPermArrays encEnv) encSt) wordWords
      (x, 0) vpIxZ = 0 :=
  ⟨rfl, rfl, by simp [vpIxZ, appendWords_natAdd]⟩

private theorem realizes_openPathStepProg {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (openPathStepProg rO wN)
      (appendWords (appendWords encValPermArrays encEnv) encOpenPathState) encOpenPathState
      (openPathStepSafe rS wS rO wN) (fun _ _ => 0) := by
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encOpenPathState
  let enc1 := appendWords enc0 wordWords
  have hz := vp_pureZero enc0
  have hmode1 := open_writeSlot_realizes encEnv hR hW OpenPathState.cur 2
    (fun st => by simp [encOpenPathState_coord_2])
  have hd_seq := open_mode0_realizes encEnv hR hW
  have hfull := hz.bind₀ (vp_branch₀ (enc := enc1) (vpIxS 0) vpIxZ hd_seq hmode1)
  refine (hfull.congr fun x => by
    unfold openPathStepProg
    dsimp only
    rw [PFunctor.FreeM.bind_eq_bind]
    congr 1
    funext z0
    simp [enc1, enc0, vpIxS, vpIxZ, encOpenPathState_coord_0, appendWords_castAdd,
      appendWords_natAdd]).consequence (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hlen_f, hd_fr, hbody⟩ := h
  refine ⟨trivial, ?_⟩
  obtain ⟨hcs0, hcr0, hvpZ⟩ := vp_pureZero_eval encEnv encOpenPathState x s
  have hvp0 : enc1 (x, 0) (vpIxS 0) = x.2.mode := by
    simp [enc1, enc0, vpIxS, encOpenPathState_coord_0, appendWords_castAdd, appendWords_natAdd]
  rw [hcr0, hcs0, hvp0, hvpZ]
  refine vp_mode0_ite
    (fun _ h0 => ⟨hw, hw_pos, hpb, h0.1, h0.2.1, rfl, h0.2.2.1, h0.2.2.2⟩)
    (fun _ h1 => ⟨hw, hw_pos, hpb, h1.2.1, h1.1, rfl, h1.2.2.2⟩)
    hbody

private theorem cyc_rDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState =>
        readPackedGenProg (((x.1.doneBase, 0), (1, x.1.w)), x.2.k))
      (appendWords encValPermArrays encCycleState) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.k < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals
    rcases d with ⟨a, st⟩
    obtain ⟨hw, hw_pos, hk, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hk, hmem.frontier_fits.of_le hfr⟩

private theorem cyc_rNext_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState × ℕ =>
        readPackedGenProg (((x.1.nextBase, 0), (x.1.ptrBits, x.1.w)), x.2.2))
      (appendWords encValPermArrays (appendWords encCycleState wordWords)) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2.2 < x.1.len ∧
        x.1.nextBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨a, st, idx⟩
  obtain ⟨hw, hw_pos, hpb, hidx, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem cyc_wDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState =>
        writePackedGenProg ((((x.1.doneBase, 0), (1, x.1.w)), x.2.pending), 1))
      (appendWords encValPermArrays encCycleState) WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.pending < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals
    rcases d with ⟨a, st⟩
    obtain ⟨hw, hw_pos, hp, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hp, hmem.frontier_fits.of_le hfr⟩

private theorem cyc_pureDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState =>
        (pure ⟨0, x.2.k + 1, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      (appendWords encValPermArrays encCycleState) encCycleState
      (fun w x _ => Fits w (x.2.k + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem cyc_pureEnter_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState × (ℕ × ℕ) =>
        (pure ⟨1, x.2.1.k, x.2.1.k, x.2.1.k, x.2.2.2 - 1, x.2.2.1⟩ : Memory.Prog CycleState))
      (appendWords encValPermArrays (appendWords encCycleState (appendWords wordWords wordWords)))
      encCycleState (fun w x _ => 0 < w ∧ 1 ≤ x.2.2.2) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw, h1⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw.ne' | exact h1

private theorem cyc_pureStep_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState × (ℕ × ℕ) =>
        (pure ⟨1, x.2.1.k, x.2.1.start, x.2.1.cur, x.2.2.2 - 1, x.2.2.1⟩ : Memory.Prog CycleState))
      (appendWords encValPermArrays (appendWords encCycleState (appendWords wordWords wordWords)))
      encCycleState (fun w x _ => 0 < w ∧ 1 ≤ x.2.2.2) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw, h1⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw.ne' | exact h1

private theorem cyc_liftPureDone {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      (appendWords (appendWords (appendWords encValPermArrays encEnv) encCycleState) wordWords)
      encCycleState (fun w x _ => Fits w (x.1.2.k + 1)) (fun _ _ => 0) :=
  vp_liftAS cyc_pureDone_realizes

private theorem cycle_mode0_enter_realizes {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {rS : ℕ → Env × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0)) :
    let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
    let enc1 := appendWords enc0 wordWords
    Realizes .exact
      (fun p : (((ValPermArrays × Env) × CycleState) × ℕ) × ℕ =>
        (do
          let sv ← rO (p.1.1.1.2, p.1.1.2.k)
          let nx ← readPackedGenProg (((p.1.1.1.1.nextBase, 0),
            (p.1.1.1.1.ptrBits, p.1.1.1.1.w)), p.1.1.2.k)
          if nx = p.1.2 then pure ⟨0, p.1.1.2.k + 1, 0, 0, 0, 0⟩
          else pure ⟨1, p.1.1.2.k, p.1.1.2.k, p.1.1.2.k, nx - 1, sv⟩))
      (appendWords enc1 wordWords) encCycleState
      (fun w p s => rS w (p.1.1.1.2, p.1.1.2.k) s ∧
        let s₁ := (Memory.spec 0).clientState s (rO (p.1.1.1.2, p.1.1.2.k))
        p.1.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.1.ptrBits ≤ w ∧ p.1.1.2.k < p.1.1.1.1.len ∧
        p.1.1.1.1.nextBase + packedWords p.1.1.1.1.len p.1.1.1.1.ptrBits w ≤ s₁.frontier ∧
        Fits w (p.1.1.2.k + 1) ∧ p.1.2 = 0)
      (fun _ _ => 0) := by
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
  let enc1 := appendWords enc0 wordWords
  let m1 := ((7 + kEnv) + 6) + 1
  have hpureDone := cyc_liftPureDone encEnv
  have hr_k := vp_liftR encEnv (encD := appendWords enc1 wordWords) hR
    (fun p => p.1.1.1.2) (fun p => p.1.1.2.k)
    (fun i => Fin.castAdd 1 (vpIxE i)) (Fin.castAdd 1 (vpIxS 1))
    (fun _ _ => by simp [enc1, enc0, vpIxE, appendWords_castAdd, appendWords_natAdd])
    (fun _ => by simp [enc1, enc0, vpIxS, encCycleState_coord_1, appendWords_castAdd,
      appendWords_natAdd])
  have hnx_k := (vp_liftAS1 (encEnv := encEnv) (encSt := encCycleState) (encB := wordWords)
    cyc_rNext_realizes).reindex
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ => (p.1.1, p.1.1.1.2.k))
      (appendWords (appendWords enc1 wordWords) wordWords)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 i))
        (fun _ => Fin.castAdd 1 (Fin.castAdd 1 (vpIxS 1))))
      (fun _ => Fin.addCases (fun _ => by simp [enc1, enc0, appendWords_castAdd]) fun i => by
        simp [Fin.eq_zero i, enc1, enc0, vpIxS, encCycleState_coord_1, appendWords_castAdd,
          appendWords_natAdd])
  have hent_pure := cyc_pureEnter_realizes.reindex
      (fun p : (((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ) × ℕ =>
        (p.1.1.1.1.1.1, p.1.1.1.1.2, (p.1.2, p.2)))
      (appendWords (appendWords (appendWords enc1 wordWords) wordWords) wordWords)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (vpIxA i))))
        (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (vpIxS i))))
          (Fin.addCases (Fin.castAdd 1 ∘ Fin.natAdd (m1 + 1)) (Fin.natAdd (m1 + 1 + 1)))))
      (fun _ => Fin.addCases
        (fun _ => by simp only [enc1, enc0, vpIxA, appendWords_castAdd, Fin.addCases_left])
        (Fin.addCases
          (fun _ => by simp only [enc1, enc0, vpIxS, appendWords_castAdd, appendWords_natAdd,
            Fin.addCases_left, Fin.addCases_right])
          (Fin.addCases
            (fun _ => by simp only [Function.comp_apply, m1, enc1, enc0, appendWords_castAdd,
              appendWords_natAdd, Fin.addCases_left, Fin.addCases_right])
            (fun _ => by simp only [m1, enc1, enc0, appendWords_natAdd, Fin.addCases_right]))))
  let enc3 := appendWords (appendWords (appendWords enc1 wordWords) wordWords) wordWords
  have hent_if := vp_branch₀ (enc := enc3)
    (Fin.natAdd (m1 + 1 + 1) 0) (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ)))
    (hpureDone.reindex (fun p => p.1.1.1) _
      (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i)))
      (fun _ _ => by simp [enc3, enc1, enc0, appendWords_castAdd])) hent_pure
  refine ((hr_k.bind₀ (hnx_k.bind₀ hent_if)).congr fun x => by
    dsimp only [enc3, enc1, enc0, m1]
    simp only [PFunctor.FreeM.bind_eq_bind]
    congr 1
    funext sv
    congr 1
    funext nx
    simp only [vpIxZ, appendWords_castAdd, appendWords_natAdd]
    rfl).consequence
    (fun w p s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hrS, hw, hw_pos, hpb, hk, hn_fr, hk1, hz0⟩ := h
  refine ⟨hrS, ⟨hw, hw_pos, hpb, hk, hn_fr⟩, ?_⟩
  have hww (n : ℕ) : wordWords n 0 = n := rfl
  simp only [hw, readPackedGenProg, clientResult_readPackedProg, hww, Nat.add_zero, hz0,
    enc3, enc1, enc0, m1, vpIxZ, appendWords_castAdd, appendWords_natAdd]
  split_ifs with hnx0
  · exact hk1
  · exact ⟨hw_pos, by omega⟩

private theorem cycle_mode0_realizes {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {rS : ℕ → Env × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0)) :
    let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
    let enc1 := appendWords enc0 wordWords
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (do
          let d ← readPackedGenProg (((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.k)
          if d = x.2 then
            let sv ← rO (x.1.1.2, x.1.2.k)
            let nx ← readPackedGenProg (((x.1.1.1.nextBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)),
              x.1.2.k)
            if nx = x.2 then pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩
            else pure ⟨1, x.1.2.k, x.1.2.k, x.1.2.k, nx - 1, sv⟩
          else pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩))
      enc1 encCycleState
      (fun w p s => p.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.ptrBits ≤ w ∧ p.1.2.k < p.1.1.1.len ∧
        Fits w (p.1.2.k + 1) ∧ p.2 = 0 ∧
        p.1.1.1.doneBase + packedWords p.1.1.1.len 1 w ≤ s.frontier ∧
        (readPacked p.1.1.1.doneBase 1 w s.mem p.1.2.k = p.2 →
          rS w (p.1.1.2, p.1.2.k) s ∧
          p.1.1.1.nextBase + packedWords p.1.1.1.len p.1.1.1.ptrBits w ≤
            ((Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.k))).frontier))
      (fun _ _ => 0) := by
  let m1 := ((7 + kEnv) + 6) + 1
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
  let enc1 := appendWords enc0 wordWords
  have hpureDone := cyc_liftPureDone encEnv
  have henter := cycle_mode0_enter_realizes encEnv hR
  refine (((vp_liftAS (encEnv := encEnv) cyc_rDone_realizes).bind₀
    (vp_branch₀ (enc := appendWords enc1 wordWords) (Fin.natAdd m1 0) (Fin.castAdd 1 vpIxZ)
      henter (hpureDone.reindex Prod.fst _ (Fin.castAdd 1)
        (fun _ _ => by simp [enc1, enc0, appendWords_castAdd])))).congr fun x => by
    simp only [PFunctor.FreeM.bind_eq_bind,
      show ∀ p : (((ValPermArrays × Env) × CycleState) × ℕ) × ℕ,
        appendWords enc1 wordWords p (Fin.natAdd m1 0) = p.2 from
          fun _ => by
            dsimp only [m1, enc1, enc0]
            simp [appendWords_natAdd],
      show ∀ p : (((ValPermArrays × Env) × CycleState) × ℕ) × ℕ,
        appendWords enc1 wordWords p (Fin.castAdd 1 vpIxZ) = p.1.2 from
          fun _ => by simp [enc1, enc0, vpIxZ, appendWords_castAdd,
            appendWords_natAdd]]).consequence (fun w p s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk, hk1, hz0, hd_fr, hrest⟩ := h
  refine ⟨⟨hw, hw_pos, hk, hd_fr⟩, ?_⟩
  have hcs1 (b k n : ℕ) :
      (Memory.spec 0).clientState s (readPackedProg b 0 k w n) = s := rfl
  have hww (n : ℕ) : wordWords n 0 = n := rfl
  simp only [hw, readPackedGenProg, clientResult_readPackedProg, hcs1, hww, Nat.add_zero,
    m1, enc1, enc0, vpIxZ, appendWords_castAdd, appendWords_natAdd]
  by_cases hdk : readPacked p.1.1.1.doneBase 1 w s.mem p.1.2.k = p.2
  · rw [ite_eq_left hdk]
    have ⟨hrS, hn_fr⟩ := hrest hdk
    exact ⟨hrS, trivial, hw_pos, hpb, hk, hn_fr, hk1, hz0⟩
  · rw [ite_eq_right hdk]
    exact hk1

private theorem cycle_mode1_close_realizes {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {wN : (Env × ℕ) × ℕ → Memory.Prog Unit} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
    let enc1 := appendWords enc0 wordWords
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (do
          wN ((x.1.1.2, x.1.2.pending), x.1.2.saved)
          writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.pending), 1)
          pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩))
      enc1 encCycleState
      (fun w p s => wS w ((p.1.1.2, p.1.2.pending), p.1.2.saved) s ∧
        let t₁ := (Memory.spec 0).clientState s (wN ((p.1.1.2, p.1.2.pending), p.1.2.saved))
        (p.1.1.1.w = w ∧ 0 < w ∧ p.1.2.pending < p.1.1.1.len ∧
          p.1.1.1.doneBase + packedWords p.1.1.1.len 1 w ≤ t₁.frontier) ∧
        Fits w (p.1.2.k + 1))
      (fun _ _ => 0) := by
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
  let enc1 := appendWords enc0 wordWords
  have hpureDone := cyc_liftPureDone encEnv
  have hwd_pend := vp_liftAS (encEnv := encEnv) cyc_wDone_realizes
  have hw_close := vp_liftW encEnv (encD := enc1) hW
    (fun x => x.1.1.2) (fun x => x.1.2.pending) (fun x => x.1.2.saved)
    vpIxE (vpIxS 3) (vpIxS 5)
    (fun _ _ => by simp [enc1, enc0, vpIxE, appendWords_castAdd, appendWords_natAdd])
    (fun _ => by simp [enc1, enc0, vpIxS, encCycleState_coord_3, appendWords_castAdd,
      appendWords_natAdd])
    (fun _ => by simp [enc1, enc0, vpIxS, encCycleState_coord_5, appendWords_castAdd,
      appendWords_natAdd])
  refine (vp_seq₀ hw_close (vp_seq₀ hwd_pend hpureDone)).congr fun x => rfl

private theorem cycle_mode1_branch_realizes {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) :
    let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
    let enc1 := appendWords enc0 wordWords
    let enc2 := appendWords (appendWords enc1 wordWords) wordWords
    Realizes .exact
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ =>
        (if p.2 = p.1.1.2 then pure ⟨0, p.1.1.1.2.k + 1, 0, 0, 0, 0⟩
         else pure ⟨1, p.1.1.1.2.k, p.1.1.1.2.start, p.1.1.1.2.cur, p.2 - 1, p.1.2⟩ :
          Memory.Prog CycleState))
      enc2 encCycleState
      (fun w p _ => Fits w (p.1.1.1.2.k + 1) ∧ (p.2 ≠ p.1.1.2 → 0 < w ∧ 1 ≤ p.2))
      (fun _ _ => 0) := by
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
  let enc1 := appendWords enc0 wordWords
  let m1 := ((7 + kEnv) + 6) + 1
  have hpureDone := cyc_liftPureDone encEnv
  have hstep_pure : Realizes .exact
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ =>
        (pure ⟨1, p.1.1.1.2.k, p.1.1.1.2.start, p.1.1.1.2.cur, p.2 - 1, p.1.2⟩ :
          Memory.Prog CycleState))
      (appendWords (appendWords enc1 wordWords) wordWords) encCycleState
      (fun w p _ => 0 < w ∧ 1 ≤ p.2) (fun _ _ => 0) :=
    cyc_pureStep_realizes.reindex
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ =>
        (p.1.1.1.1.1, p.1.1.1.2, (p.1.2, p.2)))
      (appendWords (appendWords enc1 wordWords) wordWords)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxA i)))
        (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxS i)))
          (Fin.addCases (Fin.castAdd 1 ∘ Fin.natAdd m1) (Fin.natAdd (m1 + 1)))))
      (fun p => Fin.addCases
        (fun _ => by
          rw [appendWords_castAdd]
          simp [m1, enc1, enc0, vpIxA])
        (Fin.addCases
          (fun _ => by
            rw [appendWords_natAdd, appendWords_castAdd]
            simp [m1, enc1, enc0, vpIxS, appendWords_castAdd, appendWords_natAdd])
          (Fin.addCases
            (fun _ => by simp only [Function.comp_apply, m1, enc1, enc0, appendWords_castAdd,
              appendWords_natAdd, Fin.addCases_left, Fin.addCases_right])
            (fun _ => by simp only [m1, enc1, enc0, appendWords_natAdd, Fin.addCases_right]))))
  refine ((vp_branch₀ (enc := appendWords (appendWords enc1 wordWords) wordWords)
    (Fin.natAdd (m1 + 1) 0) (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ))
    (hpureDone.reindex (fun p => p.1.1) (appendWords (appendWords enc1 wordWords) wordWords)
      (fun i => Fin.castAdd 1 (Fin.castAdd 1 i))
      (fun _ _ => by simp [enc1, enc0, appendWords_castAdd]))
    hstep_pure).congr fun p => by
      dsimp only [m1, enc1, enc0]
      simp [vpIxZ, appendWords_castAdd, appendWords_natAdd]).consequence
    (fun w p _ _ _ h => ?_) (fun _ _ => le_rfl)
  dsimp only [m1, enc1, enc0]
  simp only [vpIxZ, appendWords_castAdd, appendWords_natAdd]
  split_ifs with hpeq
  · exact h.1
  · exact h.2 hpeq

private theorem cycle_mode1_step_realizes {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
    let enc1 := appendWords enc0 wordWords
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (do
          let v ← rO (x.1.1.2, x.1.2.cur)
          wN ((x.1.1.2, x.1.2.pending), x.1.2.saved)
          writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.pending), 1)
          let nx ← readPackedGenProg (((x.1.1.1.nextBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)),
            x.1.2.cur)
          if nx = x.2 then pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩
          else pure ⟨1, x.1.2.k, x.1.2.start, x.1.2.cur, nx - 1, v⟩))
      enc1 encCycleState
      (fun w p s => rS w (p.1.1.2, p.1.2.cur) s ∧
        let t₁ := (Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.cur))
        wS w ((p.1.1.2, p.1.2.pending), p.1.2.saved) t₁ ∧
        let t₂ := (Memory.spec 0).clientState t₁ (wN ((p.1.1.2, p.1.2.pending), p.1.2.saved))
        (p.1.1.1.w = w ∧ 0 < w ∧ p.1.2.pending < p.1.1.1.len ∧
          p.1.1.1.doneBase + packedWords p.1.1.1.len 1 w ≤ t₂.frontier) ∧
        let t₃ := (Memory.spec 0).clientState t₂
          (writePackedGenProg ((((p.1.1.1.doneBase, 0), (1, p.1.1.1.w)), p.1.2.pending), 1))
        let nx := (Memory.spec 0).clientResult t₃
          (readPackedGenProg (((p.1.1.1.nextBase, 0), (p.1.1.1.ptrBits, p.1.1.1.w)), p.1.2.cur))
        (p.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.ptrBits ≤ w ∧ p.1.2.cur < p.1.1.1.len ∧
          p.1.1.1.nextBase + packedWords p.1.1.1.len p.1.1.1.ptrBits w ≤ t₃.frontier) ∧
        Fits w p.1.2.k.succ ∧ (nx ≠ p.2 → 0 < w ∧ 1 ≤ nx))
      (fun _ _ => 0) := by
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
  let enc1 := appendWords enc0 wordWords
  have hwd_pend := vp_liftAS (encEnv := encEnv) cyc_wDone_realizes
  have hr_cur := vp_liftR encEnv (encD := enc1) hR
    (fun x => x.1.1.2) (fun x => x.1.2.cur) vpIxE (vpIxS 4)
    (fun _ _ => by simp [enc1, enc0, vpIxE, appendWords_castAdd, appendWords_natAdd])
    (fun _ => by simp [enc1, enc0, vpIxS, encCycleState_coord_4, appendWords_castAdd,
      appendWords_natAdd])
  have hw_step := vp_liftW encEnv (encD := appendWords enc1 wordWords) hW
    (fun p => p.1.1.1.2) (fun p => p.1.1.2.pending) (fun p => p.1.1.2.saved)
    (fun i => Fin.castAdd 1 (vpIxE i)) (Fin.castAdd 1 (vpIxS 3)) (Fin.castAdd 1 (vpIxS 5))
    (fun _ _ => by simp [enc1, enc0, vpIxE, appendWords_castAdd, appendWords_natAdd])
    (fun _ => by simp [enc1, enc0, vpIxS, encCycleState_coord_3, appendWords_castAdd,
      appendWords_natAdd])
    (fun _ => by simp [enc1, enc0, vpIxS, encCycleState_coord_5, appendWords_castAdd,
      appendWords_natAdd])
  have hnx_cur := (vp_liftAS1 (encEnv := encEnv) (encSt := encCycleState) (encB := wordWords)
    cyc_rNext_realizes).reindex
      (fun p : (((ValPermArrays × Env) × CycleState) × ℕ) × ℕ => (p.1, p.1.1.2.cur))
      (appendWords enc1 wordWords)
      (Fin.addCases (fun i => Fin.castAdd 1 i) (fun _ => Fin.castAdd 1 (vpIxS 4)))
      (fun p => Fin.addCases (fun _ => by simp [enc1, enc0, appendWords_castAdd])
        (fun i => by
          rw [Fin.eq_zero i]
          dsimp only [enc1, enc0]
          simp [vpIxS, encCycleState_coord_4, appendWords_castAdd, appendWords_natAdd]))
  have hwd_pend' := hwd_pend.reindex Prod.fst (appendWords enc1 wordWords) (Fin.castAdd 1)
    (fun _ _ => by simp [enc1, enc0, appendWords_castAdd])
  have hstep_tail :=
    vp_seq₀ hw_step (vp_seq₀ hwd_pend' (hnx_cur.bind₀ (cycle_mode1_branch_realizes encEnv)))
  refine (hr_cur.bind₀ hstep_tail).congr fun x => by
    dsimp only [enc1, enc0]
    simp only [PFunctor.FreeM.bind_eq_bind]

private theorem realizes_cycleStepProg {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (cycleStepProg rO wN)
      (appendWords (appendWords encValPermArrays encEnv) encCycleState) encCycleState
      (cycleStepSafe rS wS rO wN) (fun _ _ => 0) := by
  let enc0 := appendWords (appendWords encValPermArrays encEnv) encCycleState
  let enc1 := appendWords enc0 wordWords
  have hz := vp_pureZero enc0
  have hmode0 := cycle_mode0_realizes encEnv hR
  have hclose := cycle_mode1_close_realizes encEnv hW
  have hstep := cycle_mode1_step_realizes encEnv hR hW
  have hmode1 := vp_branch₀ (enc := enc1) (vpIxS 4) (vpIxS 2) hclose hstep
  have hfull := hz.bind₀ (vp_branch₀ (enc := enc1) (vpIxS 0) vpIxZ hmode0 hmode1)
  refine (hfull.congr fun x => by
    unfold cycleStepProg
    dsimp only
    rw [PFunctor.FreeM.bind_eq_bind]
    congr 1
    funext z0
    simp [enc1, enc0, vpIxS, vpIxZ, encCycleState_coord_0, encCycleState_coord_2,
      encCycleState_coord_4, appendWords_castAdd, appendWords_natAdd]).consequence
    (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hlen_f, hd_fr, hbody⟩ := h
  refine ⟨trivial, ?_⟩
  obtain ⟨hcs0, hcr0, hvpZ⟩ := vp_pureZero_eval encEnv encCycleState x s
  have hvp0 : enc1 (x, 0) (vpIxS 0) = x.2.mode := by
    simp [enc1, enc0, vpIxS, encCycleState_coord_0, appendWords_castAdd, appendWords_natAdd]
  have hvp4 : enc1 (x, 0) (vpIxS 4) = x.2.cur := by
    simp [enc1, enc0, vpIxS, encCycleState_coord_4, appendWords_castAdd, appendWords_natAdd]
  have hvp2 : enc1 (x, 0) (vpIxS 2) = x.2.start := by
    simp [enc1, enc0, vpIxS, encCycleState_coord_2, appendWords_castAdd, appendWords_natAdd]
  rw [hcr0, hcs0, hvp0, hvpZ, hvp4, hvp2]
  refine vp_mode0_ite
    (fun _ h0 => ⟨hw, hw_pos, hpb, h0.1, h0.2.1, rfl, h0.2.2.1, h0.2.2.2⟩)
    (fun _ hbody => by
      by_cases hcs : x.2.cur = x.2.start
      · rw [ite_eq_left hcs] at hbody ⊢
        obtain ⟨hk1, hpend, hwS, hdw⟩ := hbody
        exact ⟨hwS, ⟨hw, hw_pos, hpend, hdw⟩, hk1⟩
      · rw [ite_eq_right hcs] at hbody ⊢
        obtain ⟨hk1, hpend, hcur, hrS, hwS, hdw, hn_fr⟩ := hbody
        exact ⟨hrS, hwS, ⟨hw, hw_pos, hpend, hdw⟩, ⟨hw, hw_pos, hpb, hcur, hn_fr⟩, hk1,
          fun _ => ⟨hw_pos, by omega⟩⟩)
    hbody

private theorem fillDone_realizes :
    Realizes .exact (fun a : ValPermArrays => fillConstProg a.doneBase 0 a.doneWords)
      encValPermArrays WordEncoding.encode (fun _ a s => a.doneBase + a.doneWords ≤ s.frontier)
      (fun _ _ => 0) := by
  realize [realizes_fillConstProg]
  exact h

private theorem openInit_realizes :
    Realizes .exact (fun _ : ValPermArrays => (pure ⟨0, 0, 0⟩ : Memory.Prog OpenPathState))
      encValPermArrays encOpenPathState (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem cycInit_realizes :
    Realizes .exact (fun _ : ValPermArrays => (pure ⟨0, 0, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      encValPermArrays encCycleState (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem vp_unitUnit :
    Realizes .exact (fun _ : Unit => (pure () : Memory.Prog Unit)) WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem vp_lt_len_cond {Env St : Type} {kEnv kSt : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin kSt → ℕ))
    (kIdx : Fin kSt) (kOf : St → ℕ) (hcoord : ∀ st, encSt st kIdx = kOf st)
    (d : ValPermArrays × Env) (st : St) :
    test (.lt (Fin.natAdd (7 + kEnv) kIdx) (Fin.castAdd kSt (Fin.castAdd kEnv 4)))
      (appendWords (appendWords encValPermArrays encEnv) encSt (d, st)) ↔ kOf st < d.1.len := by
  simp [test, Cond.Holds, hcoord, appendWords_castAdd, appendWords_natAdd,
    encValPermArrays_coord_4]

/-- Uniform parameter-free `Realizes .exact` certificate for `twoPassValPermProg`. -/
theorem realizes_twoPassValPermProg {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (twoPassValPermProg rO wN) (appendWords encValPermArrays encEnv)
      WordEncoding.encode (TwoPassValPermPre rO wN rS wS) (fun _ _ => 0) := by
  let encD := appendWords encValPermArrays encEnv
  let hr {α : Type} {k : ℕ} {f : ValPermArrays → Memory.Prog α} {eo : α ↪ (Fin k → ℕ)}
      {S : ℕ → ValPermArrays → Memory.State → Prop}
      (hf : Realizes .exact f encValPermArrays eo S (fun _ _ => 0)) :=
    hf.reindex Prod.fst encD (Fin.castAdd kEnv)
      (fun _ _ => by simp [encD, appendWords_castAdd])
  have hopen_w := Realizes.while₀ encD encOpenPathState
    (.lt (Fin.natAdd (7 + kEnv) 1) (Fin.castAdd 3 (Fin.castAdd kEnv 4)))
    (fun x => 2 * x.1.1.len) (realizes_openPathStepProg encEnv hR hW)
    (openPathStep_cost_pos rO wN)
  have hcyc_w := Realizes.while₀ encD encCycleState
    (.lt (Fin.natAdd (7 + kEnv) 1) (Fin.castAdd 6 (Fin.castAdd kEnv 4)))
    (fun x => 3 * x.1.1.len) (realizes_cycleStepProg encEnv hR hW) (cycleStep_cost_pos rO wN)
  have hopen_cond := vp_lt_len_cond encEnv encOpenPathState 1 OpenPathState.k
    (fun st => by simp [encOpenPathState_coord_1])
  have hcyc_cond := vp_lt_len_cond encEnv encCycleState 1 CycleState.k
    (fun st => by simp [encCycleState_coord_1])
  have hpure_u := vp_unitUnit.reindex (fun _ : (ValPermArrays × Env) × CycleState => ())
    (appendWords encD encCycleState) (fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
  have hseq := (vp_seq₀ (hr fillDone_realizes) (vp_seq₀ ((hr openInit_realizes).bind₀ hopen_w)
    ((hr cycInit_realizes).bind₀ hcyc_w))).bind₀ hpure_u
  have hcongr_open (d : ValPermArrays × Env) := boundedWhile_congr
    (fun (d : ValPermArrays × Env) (st : OpenPathState) =>
      test (.lt (Fin.natAdd (7 + kEnv) 1) (Fin.castAdd 3 (Fin.castAdd kEnv 4)))
        (appendWords encD encOpenPathState (d, st)))
    (fun (d : ValPermArrays × Env) (st : OpenPathState) => st.k < d.1.len)
    (d := d) (d' := d) (body := openPathStepProg rO wN) (body' := openPathStepProg rO wN)
    (fun st => hopen_cond d st) (fun _ => rfl) (2 * d.1.len) ⟨0, 0, 0⟩
  refine (hseq.congr (p' := twoPassValPermProg rO wN) fun d => by
    unfold twoPassValPermProg
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind, bind_assoc]
    congr 1
    funext _
    congr 1
    · exact hcongr_open d
    · funext _
      congr 1
      · exact boundedWhile_congr _ _ (d := d) (d' := d)
          (body := cycleStepProg rO wN) (body' := cycleStepProg rO wN)
          (fun st => hcyc_cond d st) (fun _ => rfl) (3 * d.1.len) ⟨0, 0, 0, 0, 0, 0⟩).consequence
    (fun w d s _ _ ⟨_, hw_pos, _, _, hd_fr, hwo, hwc⟩ => ?_) (fun _ _ => le_rfl)
  have hcr_p (s : Memory.State) (a : CycleState) :
      (Memory.spec 0).clientResult s (pure a) = a := rfl
  have hcs_p (s : Memory.State) (a : CycleState) :
      (Memory.spec 0).clientState s (pure a) = s := rfl
  refine ⟨⟨hd_fr, ⟨trivial, whileSafe_imp _ _ (fun st => (hopen_cond d st).symm) (fun _ => rfl)
    (fun _ _ _ hs => hs) hwo⟩, trivial, whileSafe_imp _ _ (fun st => (hcyc_cond d st).symm)
      (fun _ => rfl) (fun _ _ _ hs => hs)
      (by simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, hcongr_open d, hcr_p, hcs_p]
        using hwc)⟩,
    trivial⟩

/-! ## Packed Specialization (`permutePackedProg`) -/

private theorem realizes_permReadProg :
    Realizes .exact permReadProg WordEncoding.encode WordEncoding.encode permReadSafe
      (fun _ _ => 0) := by
  unfold permReadProg
  realize [realizes_readPackedGen]
  rcases d with ⟨p, idx⟩
  obtain ⟨hw, hw_pos, hvB, hidx, hfr⟩ := h (by omega)
  exact ⟨p.cap, hw.symm, hw_pos, hvB, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem realizes_permWriteProg :
    Realizes .exact permWriteProg WordEncoding.encode WordEncoding.encode permWriteSafe
      (fun _ _ => 0) := by
  unfold permWriteProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨p, idx⟩, val⟩
    obtain ⟨hw, hw_pos, hiB, hvB, hidx, hd_lt, hd_fr, hv_fr⟩ := h (by omega)
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    first
    | exact ⟨p.len, hw.symm, hw_pos, hiB, hidx, hmem.frontier_fits.of_le hd_fr⟩
    | exact ⟨p.cap, hw.symm, hw_pos, hvB, hw ▸ hd_lt, hmem.frontier_fits.of_le hv_fr⟩

private theorem readPacked_writePacked_ico_disjoint' {br Nr kr bw Nw kw w ir iw val : ℕ}
    {m : ℕ → ℕ} (hw : 0 < w) (hir : ir < Nr) (hiw : iw < Nw)
    (hd : Disjoint (Set.Ico br (br + packedWords Nr kr w))
      (Set.Ico bw (bw + packedWords Nw kw w))) :
    readPacked br kr w (writePacked bw kw w m iw val) ir = readPacked br kr w m ir :=
  readPacked_congr hw (fun _ ⟨ha1, ha2⟩ =>
    writePacked_outside hw m hiw val fun hb =>
      Set.disjoint_left.mp hd ⟨ha1, ha2⟩ hb) hir

private theorem permutePacked_write_spec {w : ℕ} {s₀ : Memory.State}
    {a : ValPermArrays} {nF : Fin a.len → Option (Fin a.len)} {p : PackedPermEnv}
    {dstIdx : Fin p.len → Fin p.cap} (hl : a.len = p.len) (hw : p.w = w) (hw_pos : 0 < w)
    (hvB : p.valBits ≤ w) (hiB : p.idxBits ≤ w) (hinj : Function.Injective dstIdx)
    (hvals_fr : 0 < p.valBits → p.valsBase + packedWords p.cap p.valBits w ≤ s₀.frontier)
    (hdst_fr : 0 < p.valBits → p.dstBase + packedWords p.len p.idxBits w ≤ s₀.frontier)
    (hv_d : Disjoint p.valsReg p.dstReg)
    (hnF : ∀ i j, nF (i.cast hl.symm) = some j ↔ (dstIdx i).val = j.val)
    {t : Memory.State} (i : Fin a.len) (v : ℕ)
    (htfr : t.frontier = s₀.frontier) (hwt : Memory.WellFormed w t)
    (hdst_t : 0 < p.valBits → ∀ j : Fin p.len,
      readPacked p.dstBase p.idxBits w t.mem j.val = (dstIdx j).val)
    (hv_ok : v < 2 ^ p.valBits) :
    permWriteSafe w ((p, i.val), v) t ∧
    Memory.FramedTriple w t (permWriteProg ((p, i.val), v)) 6 p.valsReg fun _ t' =>
      (t'.frontier = t.frontier ∧ Memory.WellFormed w t') ∧
      (t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        (0 < p.valBits → ∀ j : Fin p.len,
          readPacked p.dstBase p.idxBits w t'.mem j.val = (dstIdx j).val)) ∧
      readPacked p.valsBase p.valBits w t'.mem (dstIdx (i.cast hl)).val = v ∧
      (∀ j ≠ i, readPacked p.valsBase p.valBits w t'.mem (dstIdx (j.cast hl)).val =
        readPacked p.valsBase p.valBits w t.mem (dstIdx (j.cast hl)).val) ∧
      (∀ j, nF i ≠ some j → readPacked p.valsBase p.valBits w t'.mem j.val =
        readPacked p.valsBase p.valBits w t.mem j.val) := by
  dsimp only [permWriteSafe]
  refine ⟨fun hv0 => ⟨hw, hw_pos, hiB, hvB, hl ▸ i.isLt,
      (hdst_t hv0 (i.cast hl)) ▸ (dstIdx (i.cast hl)).isLt,
      (by
        rw [htfr]
        exact hdst_fr hv0),
      (by
        rw [htfr]
        exact hvals_fr hv0)⟩, ?_⟩
  unfold permWriteProg
  dsimp only
  by_cases hv0 : 0 < p.valBits
  · rw [ite_eq_left hv0, hw]
    have hr_d := (framedTriple_readPackedGen (base := p.dstBase) (offset := 0) (k := p.idxBits)
      (s := t) (N := p.len) (idx := i.val) hw_pos (hl ▸ i.isLt)
      (by
        rw [htfr, Nat.add_zero]
        exact hdst_fr hv0)).mono le_rfl
      fun r t' h => by simpa only [Nat.add_zero] using h
    have hidx_eq : readPacked p.dstBase p.idxBits w t.mem i.val =
        (dstIdx (i.cast hl)).val := hdst_t hv0 (i.cast hl)
    have hw_v := (framedTriple_writePackedGen (base := p.valsBase) (offset := 0) (k := p.valBits)
      (S := p.valsReg) (s := t) (N := p.cap) (idx := (dstIdx (i.cast hl)).val) (val := v)
      hw_pos hvB (dstIdx (i.cast hl)).isLt hwt
      (by
        rw [htfr, Nat.add_zero]
        exact hvals_fr hv0)
      (fun x hx => by
        simpa [PackedPermEnv.valsReg, hv0, hw, Nat.add_zero] using hx)).mono le_rfl
      fun r t' h => by simpa only [Nat.add_zero] using h
    refine (hr_d.call (c₂ := 4) (Set.empty_subset _) fun r t' ⟨hr_r, ht'⟩ _ => ?_).mono
      (by omega) fun _ _ h => h
    subst t'
    rw [hr_r, hidx_eq]
    refine hw_v.call (c₂ := 0) subset_rfl fun _ t'' ⟨_, ht''⟩ _ =>
      Memory.FramedTriple.pure (a := ()) ?_
    subst ht''
    refine ⟨⟨rfl, hwt.frontier_fits, writePacked_lt_two_pow hvB hwt.mem_fits _ _⟩,
      ⟨htfr, ⟨hwt.frontier_fits, writePacked_lt_two_pow hvB hwt.mem_fits _ _⟩, fun _ j => ?_⟩,
      ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [readPacked_writePacked_ico_disjoint' hw_pos j.isLt (dstIdx (i.cast hl)).isLt
        (by simpa [PackedPermEnv.dstReg, PackedPermEnv.valsReg, hv0, hw] using hv_d.symm),
        hdst_t hv0 j]
    · exact readPacked_writePacked_self _ _ _ _ _ hv_ok
    · refine readPacked_writePacked_of_ne hw_pos _ (fun heq => hj ?_) _
      exact Fin.ext (by simpa using congrArg Fin.val (hinj (Fin.ext heq)))
    · refine readPacked_writePacked_of_ne hw_pos _ (fun heq => hj ?_) _
      exact (hnF (i.cast hl) j).mpr heq.symm
  · rw [ite_eq_right hv0]
    have hv0' : p.valBits = 0 := by omega
    have hv_zero : v = 0 := by simpa [hv0'] using hv_ok
    have h0 : readPacked p.valsBase p.valBits w t.mem (dstIdx (i.cast hl)).val = 0 := by
      simpa [hv0'] using readPacked_lt p.valsBase p.valBits w t.mem (dstIdx (i.cast hl)).val
    exact .pure ⟨⟨rfl, hwt⟩, ⟨htfr, hwt, fun h => absurd h hv0⟩,
      by rw [hv_zero, h0], fun _ _ => rfl, fun _ _ => rfl⟩

private theorem permutePacked_slotRelocSpec {w : ℕ} {s₀ : Memory.State}
    {a : ValPermArrays} {nF : Fin a.len → Option (Fin a.len)} {p : PackedPermEnv}
    {dstIdx : Fin p.len → Fin p.cap} (hl : a.len = p.len) (hw : p.w = w) (hw_pos : 0 < w)
    (hc : p.len ≤ p.cap) (hvB : p.valBits ≤ w) (hiB : p.idxBits ≤ w)
    (hinj : Function.Injective dstIdx)
    (hvals_fr : 0 < p.valBits → p.valsBase + packedWords p.cap p.valBits w ≤ s₀.frontier)
    (hdst_fr : 0 < p.valBits → p.dstBase + packedWords p.len p.idxBits w ≤ s₀.frontier)
    (hfr : ∀ x ∈ p.valsReg ∪ p.dstReg, x < s₀.frontier)
    (hdisj_arr : Disjoint p.valsReg a.arrReg) (hv_d : Disjoint p.valsReg p.dstReg)
    (hv_dn : Disjoint p.valsReg a.doneReg) (hd_dn : Disjoint p.dstReg a.doneReg)
    (hnF : ∀ i j, nF (i.cast hl.symm) = some j ↔ (dstIdx i).val = j.val) :
    SlotRelocSpec permReadProg permWriteProg permReadSafe permWriteSafe
      w a p nF p.valsReg
      (fun t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (0 < p.valBits → ∀ i : Fin p.len,
          readPacked p.dstBase p.idxBits w t.mem i.val = (dstIdx i).val))
      (fun v => v < 2 ^ p.valBits)
      (fun i t => readPacked p.valsBase p.valBits w t.mem i.val)
      (fun i t => readPacked p.valsBase p.valBits w t.mem (dstIdx (i.cast hl)).val) 2 6 := by
  refine ⟨hdisj_arr, fun v hv => hv.trans_le (Nat.pow_le_pow_right two_pos hvB), ?_, ?_, ?_⟩
  · intro t t' ⟨htfr, _, hdst_t⟩ hwt' ht'fr hmod
    refine ⟨⟨ht'fr.trans htfr, hwt', fun hv0 i => ?_⟩, fun i => ?_, fun i => ?_⟩
    · rw [← hdst_t hv0 i]
      exact readPacked_congr hw_pos (fun x hx => hmod.mem_eq_of_disjoint hd_dn.symm
        (htfr ▸ hfr x (Or.inr (by
          simpa [PackedPermEnv.dstReg, hv0, hw] using hx)))
        (by simpa [PackedPermEnv.dstReg, hv0, hw] using hx)) i.isLt
    · rcases Nat.eq_zero_or_pos p.valBits with hv0 | hv0
      · have h0 := readPacked_lt p.valsBase 0 w t.mem i.val
        have h0' := readPacked_lt p.valsBase 0 w t'.mem i.val
        simp only [Nat.pow_zero] at h0 h0'
        simp [hv0, show readPacked p.valsBase 0 w t'.mem i.val = 0 by omega,
          show readPacked p.valsBase 0 w t.mem i.val = 0 by omega]
      · exact readPacked_congr hw_pos (fun x hx => hmod.mem_eq_of_disjoint hv_dn.symm
          (htfr ▸ hfr x (Or.inl (by
            simpa [PackedPermEnv.valsReg, hv0, hw] using hx)))
          (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)) (i.isLt.trans_le (hl ▸ hc))
    · rcases Nat.eq_zero_or_pos p.valBits with hv0 | hv0
      · have h0 := readPacked_lt p.valsBase 0 w t.mem (dstIdx (i.cast hl)).val
        have h0' := readPacked_lt p.valsBase 0 w t'.mem (dstIdx (i.cast hl)).val
        simp only [Nat.pow_zero] at h0 h0'
        simp [hv0, show readPacked p.valsBase 0 w t'.mem (dstIdx (i.cast hl)).val = 0 by omega,
          show readPacked p.valsBase 0 w t.mem (dstIdx (i.cast hl)).val = 0 by omega]
      · exact readPacked_congr hw_pos (fun x hx => hmod.mem_eq_of_disjoint hv_dn.symm
          (htfr ▸ hfr x (Or.inl (by
            simpa [PackedPermEnv.valsReg, hv0, hw] using hx)))
          (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)) (dstIdx (i.cast hl)).isLt
  · intro t i ⟨htfr, _, _⟩ _
    refine ⟨fun hv0 => ⟨hw, hw_pos, hvB, Nat.lt_of_lt_of_le (hl ▸ i.isLt) hc,
      (by
        rw [htfr]
        exact hvals_fr hv0)⟩, ?_⟩
    unfold permReadProg
    dsimp only
    by_cases hv0 : 0 < p.valBits
    · rw [ite_eq_left hv0, hw]
      exact (framedTriple_readPackedGen (base := p.valsBase) (offset := 0) (k := p.valBits)
        (N := p.cap) hw_pos (Nat.lt_of_lt_of_le (hl ▸ i.isLt) hc)
        (by
          rw [htfr, Nat.add_zero]
          exact hvals_fr hv0)).mono le_rfl
        fun r t' h => by simpa only [Nat.add_zero] using h
    · rw [ite_eq_right hv0]
      have hv0' : p.valBits = 0 := by omega
      have h0 : readPacked p.valsBase p.valBits w t.mem i.val = 0 := by
        simpa [hv0'] using readPacked_lt p.valsBase p.valBits w t.mem i.val
      exact .pure ⟨h0.symm, rfl⟩
  · intro t i v ⟨htfr, hwt, hdst_t⟩ _ hv_ok
    exact permutePacked_write_spec hl hw hw_pos hvB hiB hinj hvals_fr hdst_fr hv_d hnF i v
      htfr hwt hdst_t hv_ok

/-- Framed correctness-and-cost triple for `permutePackedProg`. -/
theorem permutePackedProg_framedTriple {w : ℕ} {s₀ : Memory.State}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)}
    (hwf : Memory.WellFormed w s₀) (ha : ValPermArraysValid w a nF pF s₀)
    (hg : ValPermGraph a.len nF pF) {p : PackedPermEnv} {dstIdx : Fin p.len → Fin p.cap}
    (hl : a.len = p.len) (hw : p.w = w) (hc : p.len ≤ p.cap) (hvB : p.valBits ≤ w)
    (hiB : p.idxBits ≤ w) (hinj : Function.Injective dstIdx)
    (hfr : ∀ x ∈ p.valsReg ∪ p.dstReg, x < s₀.frontier)
    (hdj : List.Pairwise Disjoint [p.valsReg, p.dstReg, a.nextReg, a.prevReg, a.doneReg])
    (hdst : 0 < p.valBits → ∀ i : Fin p.len,
      readPacked p.dstBase p.idxBits w s₀.mem i.val = (dstIdx i).val)
    (hnF : ∀ i j, nF (i.cast hl.symm) = some j ↔ (dstIdx i).val = j.val) :
    PermutePackedPre w (a, p) s₀ ∧
    Memory.FramedTriple w s₀ (permutePackedProg (a, p)) (a.doneWords + 84 * a.len)
      (a.doneReg ∪ p.valsReg) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧
        ∀ i : Fin p.len,
          readPacked p.valsBase p.valBits w t.mem (dstIdx i).val =
            readPacked p.valsBase p.valBits w s₀.mem i.val := by
  have hdj_p := hdj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at hdj_p
  obtain ⟨⟨hv_d, hv_n, hv_p, hv_dn⟩, ⟨_, _, hd_dn⟩, _⟩ := hdj_p
  have hdisj_arr : Disjoint p.valsReg a.arrReg := by
    simp only [ValPermArrays.arrReg]
    exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hv_n, hv_p⟩, hv_dn⟩
  have hreg_fr (cond : Bool) (b len bits : ℕ)
      (hsub : ∀ x ∈ Set.Ico b (b + packedWords len bits w), x ∈ p.valsReg ∪ p.dstReg) :
      b + packedWords len bits w ≤ s₀.frontier := by
    by_contra hgt
    have hm : b + packedWords len bits w - 1 ∈ Set.Ico b (b + packedWords len bits w) := by
      have : 0 < packedWords len bits w := by simp [packedWords]
      simp only [Set.mem_Ico]
      omega
    have := hfr _ (hsub _ hm)
    omega
  have hvals_fr : 0 < p.valBits → p.valsBase + packedWords p.cap p.valBits w ≤ s₀.frontier :=
    fun hv0 => hreg_fr true _ _ _ fun _ hx =>
      Or.inl (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)
  have hdst_fr : 0 < p.valBits → p.dstBase + packedWords p.len p.idxBits w ≤ s₀.frontier :=
    fun hv0 => hreg_fr true _ _ _ fun _ hx =>
      Or.inr (by simpa [PackedPermEnv.dstReg, hv0, hw] using hx)
  have hspec : SlotRelocSpec permReadProg permWriteProg permReadSafe permWriteSafe
      w a p nF p.valsReg
      (fun t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (0 < p.valBits → ∀ i : Fin p.len,
          readPacked p.dstBase p.idxBits w t.mem i.val = (dstIdx i).val))
      (fun v => v < 2 ^ p.valBits)
      (fun i t => readPacked p.valsBase p.valBits w t.mem i.val)
      (fun i t => readPacked p.valsBase p.valBits w t.mem (dstIdx (i.cast hl)).val) 2 6 :=
    permutePacked_slotRelocSpec hl hw ha.w_pos hc hvB hiB hinj hvals_fr hdst_fr
      hfr hdisj_arr hv_d hv_dn hd_dn hnF
  obtain ⟨hpre, hft⟩ := twoPassValPermProg_framedTriple hwf ha hg ⟨rfl, hwf, hdst⟩
    (fun i => readPacked_lt _ _ _ _ _) hspec
  refine ⟨hpre, hft.mono (by omega) fun _ t ⟨htp, _, hres⟩ => ⟨htp, fun i => ?_⟩⟩
  simpa using hres (i.cast hl.symm)

/-- Uniform exact-basis realization of `permutePackedProg`. -/
theorem realizes_permutePackedProg :
    Realizes .exact permutePackedProg WordEncoding.encode WordEncoding.encode PermutePackedPre
      (fun _ _ => 0) :=
  realizes_twoPassValPermProg encPackedPermEnv realizes_permReadProg realizes_permWriteProg

/-! ## Sorted-Merge Pointer Builder (`buildNextPrevMergeProg`) -/

private theorem NextPrevMergeValid.bounds {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    (hv : NextPrevMergeValid w e s) :
    (0 < e.oldLen → e.oldKeyBase + packedWords e.oldLen e.keyBits w ≤ s.frontier ∧
      e.oldIdxBase + packedWords e.oldLen e.idxBits w ≤ s.frontier) ∧
    (0 < e.newLen → e.newKeyBase + packedWords e.newLen e.keyBits w ≤ s.frontier ∧
      e.newIdxBase + packedWords e.newLen e.idxBits w ≤ s.frontier) ∧
    e.nextBase + e.ptrWords ≤ s.frontier ∧
    e.prevBase + e.ptrWords ≤ s.frontier := by
  have hw := hv.w_eq
  have hin_bd (cond : Bool) (b k len : ℕ) (hsub : ∀ a ∈ Set.Ico b (b + packedWords len k w),
      a ∈ e.inReg ∪ e.outReg) : b + packedWords len k w ≤ s.frontier := by
    by_contra hgt
    have hm : b + packedWords len k w - 1 ∈ Set.Ico b (b + packedWords len k w) := by
      have : 0 < packedWords len k w := by simp [packedWords]
      simp only [Set.mem_Ico]
      omega
    have := hv.all_lt _ (hsub _ hm)
    omega
  refine ⟨fun ho => ⟨hin_bd true _ _ _ (fun a ha => Or.inl (Or.inl (by
      simpa [NextPrevMergeEnv.inReg, ho, hw] using Or.inl ha))),
    hin_bd true _ _ _ (fun a ha => Or.inl (Or.inl (by
      simpa [NextPrevMergeEnv.inReg, ho, hw] using Or.inr ha)))⟩,
    fun hn => ⟨hin_bd true _ _ _ (fun a ha => Or.inl (Or.inr (by
      simpa [NextPrevMergeEnv.inReg, hn, hw] using Or.inl ha))),
    hin_bd true _ _ _ (fun a ha => Or.inl (Or.inr (by
      simpa [NextPrevMergeEnv.inReg, hn, hw] using Or.inr ha)))⟩, ?_, ?_⟩
  · by_contra hgt
    have hm : e.nextBase + e.ptrWords - 1 ∈ e.outReg := by
      left
      simp only [NextPrevMergeEnv.nextReg, Set.mem_Ico]
      have : 0 < e.ptrWords := hv.ptrWords_eq ▸ by simp [packedWords]
      omega
    have := hv.all_lt _ (Or.inr hm)
    omega
  · by_contra hgt
    have hm : e.prevBase + e.ptrWords - 1 ∈ e.outReg := by
      right
      simp only [NextPrevMergeEnv.prevReg, Set.mem_Ico]
      have : 0 < e.ptrWords := hv.ptrWords_eq ▸ by simp [packedWords]
      omega
    have := hv.all_lt _ (Or.inr hm)
    omega

private noncomputable def mergeNF {len oldLen newLen : ℕ}
    (oldKey : Fin oldLen → ℕ) (newKey : Fin newLen → ℕ)
    (oldIdx : Fin oldLen → Fin len) (newIdx : Fin newLen → Fin len)
    (po pn : ℕ) (i : Fin len) : Option (Fin len) :=
  letI := Classical.propDecidable
  if h : ∃ a : Fin oldLen, ∃ b : Fin newLen,
      a.val < po ∧ b.val < pn ∧ oldIdx a = i ∧ oldKey a = newKey b
  then some (newIdx h.choose_spec.choose) else none

private noncomputable def mergePF {len oldLen newLen : ℕ}
    (oldKey : Fin oldLen → ℕ) (newKey : Fin newLen → ℕ)
    (oldIdx : Fin oldLen → Fin len) (newIdx : Fin newLen → Fin len)
    (po pn : ℕ) (j : Fin len) : Option (Fin len) :=
  letI := Classical.propDecidable
  if h : ∃ a : Fin oldLen, ∃ b : Fin newLen,
      a.val < po ∧ b.val < pn ∧ newIdx b = j ∧ oldKey a = newKey b
  then some (oldIdx h.choose) else none

private theorem mergeNF_iff {len oldLen newLen : ℕ}
    {oldKey : Fin oldLen → ℕ} {newKey : Fin newLen → ℕ}
    {oldIdx : Fin oldLen → Fin len} {newIdx : Fin newLen → Fin len}
    (hsn : StrictMono newKey) (hio : Function.Injective oldIdx) (po pn : ℕ)
    (i j : Fin len) :
    mergeNF oldKey newKey oldIdx newIdx po pn i = some j ↔
      ∃ a : Fin oldLen, ∃ b : Fin newLen,
        a.val < po ∧ b.val < pn ∧ oldIdx a = i ∧ newIdx b = j ∧ oldKey a = newKey b := by
  classical
  dsimp only [mergeNF]
  split_ifs with h
  · constructor
    · intro hj
      exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
        h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1,
        Option.some.inj hj, h.choose_spec.choose_spec.2.2.2⟩
    · rintro ⟨a, b, _, _, hia, hjb, hk⟩
      have ha : h.choose = a := hio (h.choose_spec.choose_spec.2.2.1.trans hia.symm)
      have hb : h.choose_spec.choose = b := hsn.injective
        (h.choose_spec.choose_spec.2.2.2.symm.trans (by rw [ha, hk]))
      rw [hb, hjb]
  · exact ⟨(fun h' => by cases h'), fun ⟨a, b, ha, hb, hi, _, hk⟩ =>
      absurd ⟨a, b, ha, hb, hi, hk⟩ h⟩

private theorem mergePF_iff {len oldLen newLen : ℕ}
    {oldKey : Fin oldLen → ℕ} {newKey : Fin newLen → ℕ}
    {oldIdx : Fin oldLen → Fin len} {newIdx : Fin newLen → Fin len}
    (hso : StrictMono oldKey) (hin : Function.Injective newIdx) (po pn : ℕ)
    (i j : Fin len) :
    mergePF oldKey newKey oldIdx newIdx po pn j = some i ↔
      ∃ a : Fin oldLen, ∃ b : Fin newLen,
        a.val < po ∧ b.val < pn ∧ oldIdx a = i ∧ newIdx b = j ∧ oldKey a = newKey b := by
  classical
  dsimp only [mergePF]
  split_ifs with h
  · constructor
    · intro hi
      exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
        h.choose_spec.choose_spec.2.1, Option.some.inj hi, h.choose_spec.choose_spec.2.2.1,
        h.choose_spec.choose_spec.2.2.2⟩
    · rintro ⟨a, b, _, _, hia, hjb, hk⟩
      have hb : h.choose_spec.choose = b := hin (h.choose_spec.choose_spec.2.2.1.trans hjb.symm)
      have ha : h.choose = a := hso.injective
        (h.choose_spec.choose_spec.2.2.2.trans (by rw [hb, hk]))
      rw [ha, hia]
  · exact ⟨(fun h' => by cases h'), fun ⟨a, b, ha, hb, _, hj, hk⟩ =>
      absurd ⟨a, b, ha, hb, hj, hk⟩ h⟩

private theorem option_eq_of_some_iff {α : Type} {x y : Option α}
    (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x <;> cases y <;> simp_all

private structure MergeInv (w : ℕ) (e : NextPrevMergeEnv) (s₀ : Memory.State)
    (oldKey : Fin e.oldLen → ℕ) (newKey : Fin e.newLen → ℕ)
    (oldIdx : Fin e.oldLen → Fin e.len) (newIdx : Fin e.newLen → Fin e.len)
    (st : ℕ × ℕ) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  mod : Memory.Modifies e.outReg s₀ t
  po_le : st.1 ≤ e.oldLen
  pn_le : st.2 ≤ e.newLen
  new_zero : e.newLen = 0 → st.1 = e.oldLen ∧ st.2 = 0
  pn_lt : 0 < e.newLen → st.1 < e.oldLen → st.2 < e.newLen
  lt_old : ∀ a : Fin e.oldLen, ∀ b : Fin e.newLen,
    a.val < st.1 → st.2 ≤ b.val → oldKey a < newKey b
  lt_new : ∀ a : Fin e.oldLen, ∀ b : Fin e.newLen,
    st.1 ≤ a.val → b.val < st.2 → newKey b < oldKey a
  next_enc : EncPtrs e.nextBase e.ptrBits w e.len (mergeNF oldKey newKey oldIdx newIdx st.1 st.2)
    t.mem
  prev_enc : EncPtrs e.prevBase e.ptrBits w e.len (mergePF oldKey newKey oldIdx newIdx st.1 st.2)
    t.mem

private def mergeStepSafe (w : ℕ) (x : NextPrevMergeEnv × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let e := x.1
  let po := x.2.1
  let pn := x.2.2
  NextPrevMergeValid w e s ∧ po < e.oldLen ∧ pn < e.newLen ∧
    readPacked e.oldIdxBase e.idxBits w s.mem po < e.len ∧
    readPacked e.newIdxBase e.idxBits w s.mem pn < e.len

private theorem NextPrevMergeValid.of_frontier {w : ℕ} {e : NextPrevMergeEnv} {s t : Memory.State}
    (hv : NextPrevMergeValid w e s) (hfr : t.frontier = s.frontier) : NextPrevMergeValid w e t :=
  { hv with all_lt := fun x hx => hfr ▸ hv.all_lt x hx }

private theorem NextPrevMergeValid.in_preserved {w : ℕ} {e : NextPrevMergeEnv} {s₀ t : Memory.State}
    (hv : NextPrevMergeValid w e s₀) (hmod : Memory.Modifies e.outReg s₀ t) :
    (∀ a : Fin e.oldLen,
      readPacked e.oldKeyBase e.keyBits w t.mem a.val =
        readPacked e.oldKeyBase e.keyBits w s₀.mem a.val ∧
      readPacked e.oldIdxBase e.idxBits w t.mem a.val =
        readPacked e.oldIdxBase e.idxBits w s₀.mem a.val) ∧
    (∀ b : Fin e.newLen,
      readPacked e.newKeyBase e.keyBits w t.mem b.val =
        readPacked e.newKeyBase e.keyBits w s₀.mem b.val ∧
      readPacked e.newIdxBase e.idxBits w t.mem b.val =
        readPacked e.newIdxBase e.idxBits w s₀.mem b.val) := by
  have ho_pos : ∀ a : Fin e.oldLen, 0 < e.oldLen := fun a => Nat.zero_lt_of_lt a.isLt
  have hn_pos : ∀ b : Fin e.newLen, 0 < e.newLen := fun b => Nat.zero_lt_of_lt b.isLt
  have hpres (b len bits idx : ℕ) (hidx : idx < len)
      (hsub : Set.Ico b (b + packedWords len bits w) ⊆ e.inReg) :
      readPacked b bits w t.mem idx = readPacked b bits w s₀.mem idx :=
    readPacked_congr hv.w_pos (fun x hx => hmod.mem_eq_of_disjoint hv.disj_io
      (hv.all_lt x (Or.inl (hsub hx))) (hsub hx)) hidx
  refine ⟨fun a => ⟨hpres _ _ _ a.val a.isLt fun x hx => Or.inl (by
      simp only [ho_pos a, ↓reduceIte, hv.w_eq]
      exact Or.inl hx),
    hpres _ _ _ a.val a.isLt fun x hx => Or.inl (by
      simp only [ho_pos a, ↓reduceIte, hv.w_eq]
      exact Or.inr hx)⟩,
    fun b => ⟨hpres _ _ _ b.val b.isLt fun x hx => Or.inr (by
      simp only [hn_pos b, ↓reduceIte, hv.w_eq]
      exact Or.inl hx),
    hpres _ _ _ b.val b.isLt fun x hx => Or.inr (by
      simp only [hn_pos b, ↓reduceIte, hv.w_eq]
      exact Or.inr hx)⟩⟩

private theorem merge_encPtrs_step {w : ℕ} {e : NextPrevMergeEnv} {t : Memory.State}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    {po pn : ℕ}
    (hn_enc : EncPtrs e.nextBase e.ptrBits w e.len
      (mergeNF oldKey newKey oldIdx newIdx po pn) t.mem)
    (hp_enc : EncPtrs e.prevBase e.ptrBits w e.len
      (mergePF oldKey newKey oldIdx newIdx po pn) t.mem)
    (po' pn' : ℕ)
    (hiff : ∀ (a : Fin e.oldLen) (b : Fin e.newLen),
      (a.val < po ∧ b.val < pn ∧ oldKey a = newKey b) ↔
      (a.val < po' ∧ b.val < pn' ∧ oldKey a = newKey b)) :
    EncPtrs e.nextBase e.ptrBits w e.len (mergeNF oldKey newKey oldIdx newIdx po' pn') t.mem ∧
    EncPtrs e.prevBase e.ptrBits w e.len (mergePF oldKey newKey oldIdx newIdx po' pn') t.mem := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hn_enc i]
    congr 1
    refine option_eq_of_some_iff fun j => ?_
    rw [mergeNF_iff hsn hio, mergeNF_iff hsn hio]
    exact ⟨fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mp ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩,
      fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mpr ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩⟩
  · rw [hp_enc j]
    congr 1
    refine option_eq_of_some_iff fun i => ?_
    rw [mergePF_iff hso hin, mergePF_iff hso hin]
    exact ⟨fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mp ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩,
      fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mpr ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩⟩

private theorem mergeStep_lt_old_spec {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (hlt : oldKey ⟨st.1, hguard⟩ < newKey ⟨st.2, hpn⟩) :
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (st.1 + 1, st.2) t ∧
    (e.oldLen - (st.1 + 1)) + (e.newLen - st.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  have henc := merge_encPtrs_step hso hsn hio hin hI.next_enc hI.prev_enc (st.1 + 1) st.2
    fun a b => by
    refine ⟨fun ⟨ha, hb, hk⟩ => ⟨Nat.lt_succ_of_lt ha, hb, hk⟩, fun ⟨ha, hb, hk⟩ => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha'
    · exact ⟨ha', hb, hk⟩
    · exfalso
      have : a = poF := Fin.ext ha'
      subst this
      exact absurd hk (ne_of_gt (hI.lt_new poF b le_rfl hb))
  refine ⟨⟨hI.fr, hI.wf, hI.mod, hguard, hI.pn_le, fun h => by omega, fun _ _ => hpn,
    fun a b ha hb => ?_, fun a b ha hb => hI.lt_new a b (by omega) hb, henc.1, henc.2⟩, by omega⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha'
  · exact hI.lt_old a b ha' hb
  · have : a = poF := Fin.ext ha'
    subst this
    exact hlt.trans_le (hsn.monotone (Fin.mk_le_mk.mpr hb))

private theorem mergeStep_lt_new_end {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (hlt : newKey ⟨st.2, hpn⟩ < oldKey ⟨st.1, hguard⟩) (heq_end : st.2 + 1 = e.newLen) :
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (e.oldLen, st.2 + 1) t := by
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  have henc := merge_encPtrs_step hso hsn hio hin hI.next_enc hI.prev_enc e.oldLen (st.2 + 1)
    fun a b => by
    refine ⟨fun ⟨ha, hb, hk⟩ => ⟨ha.trans hguard, by omega, hk⟩, fun ⟨_, hb, hk⟩ => ?_⟩
    by_cases ha_lt : a.val < st.1
    · refine ⟨ha_lt, ?_, hk⟩
      by_contra hb_ge
      have := hI.lt_old a b ha_lt (by omega)
      omega
    · exfalso
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact absurd hk (ne_of_gt (hI.lt_new a b (by omega) hb'))
      · have : b = pnF := Fin.ext hb'
        subst this
        exact absurd hk (ne_of_gt (hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr (by omega)))))
  refine ⟨hI.fr, hI.wf, hI.mod, le_rfl, hpn, fun h => by omega,
    fun _ hlt' => absurd hlt' (lt_irrefl _), fun _ _ _ hb => by omega,
    fun a b ha hb => ?_, henc.1, henc.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
  · exact hI.lt_new a b (hguard.le.trans ha) hb'
  · have : b = pnF := Fin.ext hb'
    subst this
    exact hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr (hguard.le.trans ha)))

private theorem mergeStep_lt_new_spec {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (hlt : newKey ⟨st.2, hpn⟩ < oldKey ⟨st.1, hguard⟩) :
    let st' := if st.2 + 1 = e.newLen then (e.oldLen, st.2 + 1) else (st.1, st.2 + 1)
    MergeInv w e s₀ oldKey newKey oldIdx newIdx st' t ∧
    (e.oldLen - st'.1) + (e.newLen - st'.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  by_cases heq_end : st.2 + 1 = e.newLen
  · rw [ite_eq_left heq_end]
    exact ⟨mergeStep_lt_new_end hso hsn hio hin st hI hguard hpn hlt heq_end, by omega⟩
  · rw [ite_eq_right heq_end]
    have henc := merge_encPtrs_step hso hsn hio hin hI.next_enc hI.prev_enc st.1 (st.2 + 1)
      fun a b => by
      refine ⟨fun ⟨ha, hb, hk⟩ => ⟨ha, by omega, hk⟩, fun ⟨ha, hb, hk⟩ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact ⟨ha, hb', hk⟩
      · exfalso
        have : b = pnF := Fin.ext hb'
        subst this
        by_cases ha_lt : a.val < st.1
        · exact absurd hk (ne_of_lt (hI.lt_old a pnF ha_lt le_rfl))
        · exact absurd hk (ne_of_gt (hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr (by omega)))))
    refine ⟨⟨hI.fr, hI.wf, hI.mod, hguard.le, hpn, fun h => by omega, fun _ _ => by omega,
      fun a b ha hb => hI.lt_old a b ha (by omega), fun a b ha hb => ?_, henc.1, henc.2⟩, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
    · exact hI.lt_new a b ha hb'
    · have : b = pnF := Fin.ext hb'
      subst this
      exact hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr ha))

private theorem merge_eq_other_iff {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hso : StrictMono oldKey)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩) (po' : ℕ)
    (hpo' : st.1 + 1 ≤ po' ∧ (po' ≤ st.1 + 1 ∨ st.2 + 1 = e.newLen))
    {a : Fin e.oldLen} {b : Fin e.newLen} (ha : a.val < po') (hb : b.val < st.2 + 1)
    (hk : oldKey a = newKey b) (hne : a.val ≠ st.1 ∨ b.val ≠ st.2) :
    a.val < st.1 ∧ b.val < st.2 := by
  rcases hne with hne_a | hne_b
  · have ha_lt : a.val < st.1 := by
      rcases hpo'.2 with hle | _
      · omega
      · by_contra hge
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb' | hb'
        · exact absurd hk (ne_of_gt (hI.lt_new a b (by omega) hb'))
        · have hneq := hso (Fin.mk_lt_mk.mpr (by omega) : ⟨st.1, hguard⟩ < a)
          have hke : oldKey a = newKey ⟨st.2, hpn⟩ := (Fin.ext hb' : b = ⟨st.2, hpn⟩) ▸ hk
          exact absurd (hneq.trans_eq (hke.trans heq_k.symm)) (lt_irrefl _)
    have hb_lt : b.val < st.2 := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb' | hb'
      · exact hb'
      · exact absurd ((Fin.ext hb' : b = ⟨st.2, hpn⟩) ▸ hk)
          (ne_of_lt (hI.lt_old a ⟨st.2, hpn⟩ ha_lt le_rfl))
    exact ⟨ha_lt, hb_lt⟩
  · have hb_lt : b.val < st.2 := by omega
    have ha_lt : a.val < st.1 := by
      by_contra hge
      exact absurd hk (ne_of_gt (hI.lt_new a b (by omega) hb_lt))
    exact ⟨ha_lt, hb_lt⟩

private theorem merge_eq_step_iff {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hso : StrictMono oldKey) (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩) (po' : ℕ)
    (hpo' : st.1 + 1 ≤ po' ∧ (po' ≤ st.1 + 1 ∨ st.2 + 1 = e.newLen))
    (P : Fin e.oldLen → Fin e.newLen → Prop)
    (hP : ∀ a b, P a b → a.val ≠ st.1 ∨ b.val ≠ st.2) :
    (∃ a b, a.val < po' ∧ b.val < st.2 + 1 ∧ P a b ∧ oldKey a = newKey b) ↔
    (∃ a b, a.val < st.1 ∧ b.val < st.2 ∧ P a b ∧ oldKey a = newKey b) := by
  refine ⟨fun ⟨a, b, ha, hb, hPab, hk⟩ => ?_,
    fun ⟨a, b, ha, hb, hPab, hk⟩ => ⟨a, b, by omega, by omega, hPab, hk⟩⟩
  have hlt := merge_eq_other_iff hso st hI hguard hpn heq_k po' hpo' ha hb hk (hP a b hPab)
  exact ⟨a, b, hlt.1, hlt.2, hPab, hk⟩

private theorem merge_enc_update_one {w base bits len : ℕ} {mem : ℕ → ℕ} (hw : 0 < w)
    (hlen : len < 2 ^ bits) {f f' : Fin len → Option (Fin len)} {k v : Fin len}
    (hprev : EncPtrs base bits w len f mem) (hf_eq : f' k = some v)
    (hf_ne : ∀ x ≠ k, ∀ y, f' x = some y ↔ f x = some y) :
    EncPtrs base bits w len f' (writePacked base bits w mem k.val (v.val + 1)) := fun x => by
  by_cases hx : x = k
  · subst hx
    rw [readPacked_writePacked_self _ _ _ _ _ (by
      have := v.isLt
      omega), hf_eq]
    rfl
  · rw [readPacked_writePacked_of_ne hw _ (Fin.val_ne_of_ne hx),
      option_eq_of_some_iff (hf_ne x hx), hprev x]

private theorem mergeStep_eq_enc {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩) (po' : ℕ)
    (hpo' : st.1 + 1 ≤ po' ∧ (po' ≤ st.1 + 1 ∨ st.2 + 1 = e.newLen)) :
    let t₁ := writePacked e.nextBase e.ptrBits w t.mem (oldIdx ⟨st.1, hguard⟩).val
      ((newIdx ⟨st.2, hpn⟩).val + 1)
    let t₂ := writePacked e.prevBase e.ptrBits w t₁ (newIdx ⟨st.2, hpn⟩).val
      ((oldIdx ⟨st.1, hguard⟩).val + 1)
    EncPtrs e.nextBase e.ptrBits w e.len (mergeNF oldKey newKey oldIdx newIdx po' (st.2 + 1)) t₂ ∧
    EncPtrs e.prevBase e.ptrBits w e.len (mergePF oldKey newKey oldIdx newIdx po' (st.2 + 1))
      t₂ := by
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  have hnext_disj : Disjoint (Set.Ico e.nextBase (e.nextBase + packedWords e.len e.ptrBits w))
      (Set.Ico e.prevBase (e.prevBase + packedWords e.len e.ptrBits w)) := by
    simpa [NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg, hv.ptrWords_eq] using hv.disj_out
  let t₁ := writePacked e.nextBase e.ptrBits w t.mem (oldIdx poF).val ((newIdx pnF).val + 1)
  have hprev_wr : EncPtrs e.prevBase e.ptrBits w e.len
      (mergePF oldKey newKey oldIdx newIdx st.1 st.2) t₁ := fun j => by
    rw [readPacked_writePacked_ico_disjoint' hv.w_pos j.isLt (oldIdx poF).isLt hnext_disj.symm,
      hI.prev_enc j]
  refine ⟨fun i => ?_, merge_enc_update_one hv.w_pos hv.len_lt hprev_wr
    ((mergePF_iff hso hin _ _ (oldIdx poF) (newIdx pnF)).mpr
      ⟨poF, pnF, hpo'.1, Nat.lt_succ_self _, rfl, rfl, heq_k⟩)
    fun x hx i => ?_⟩
  · rw [readPacked_writePacked_ico_disjoint' hv.w_pos i.isLt (newIdx pnF).isLt hnext_disj]
    exact merge_enc_update_one hv.w_pos hv.len_lt hI.next_enc
      ((mergeNF_iff hsn hio _ _ (oldIdx poF) (newIdx pnF)).mpr
        ⟨poF, pnF, hpo'.1, Nat.lt_succ_self _, rfl, rfl, heq_k⟩)
      (fun x hx j => by
        rw [mergeNF_iff hsn hio, mergeNF_iff hsn hio]
        simpa only [and_assoc] using merge_eq_step_iff hso st hI hguard hpn heq_k po' hpo'
          (fun a b => oldIdx a = x ∧ newIdx b = j)
          (fun a _ h =>
            Or.inl (Fin.val_ne_of_ne fun he => hx (h.1.symm.trans (congrArg oldIdx he)))))
      i
  · rw [mergePF_iff hso hin, mergePF_iff hso hin]
    simpa only [and_assoc] using merge_eq_step_iff hso st hI hguard hpn heq_k po' hpo'
      (fun a b => oldIdx a = i ∧ newIdx b = x)
      (fun _ b h => Or.inr (Fin.val_ne_of_ne fun he => hx (h.2.symm.trans (congrArg newIdx he))))

private theorem mergeStep_eq_spec {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩) :
    let poF : Fin e.oldLen := ⟨st.1, hguard⟩
    let pnF : Fin e.newLen := ⟨st.2, hpn⟩
    let t₁ := writePacked e.nextBase e.ptrBits w t.mem (oldIdx poF).val ((newIdx pnF).val + 1)
    let t₂ : Memory.State := ⟨writePacked e.prevBase e.ptrBits w t₁ (newIdx pnF).val
      ((oldIdx poF).val + 1), t.frontier⟩
    let st' := if st.2 + 1 = e.newLen then (e.oldLen, st.2 + 1) else (st.1 + 1, st.2 + 1)
    Memory.Modifies e.outReg t t₂ →
    Memory.WellFormed w t₂ →
    MergeInv w e s₀ oldKey newKey oldIdx newIdx st' t₂ ∧
    (e.oldLen - st'.1) + (e.newLen - st'.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
  intro poF pnF t₁ t₂ st' hmod_step hwt₂
  by_cases heq_end : st.2 + 1 = e.newLen
  · dsimp only [st']
    rw [ite_eq_left heq_end]
    have henc := mergeStep_eq_enc hv hso hsn hio hin st hI hguard hpn heq_k e.oldLen
      ⟨hguard, Or.inr heq_end⟩
    refine ⟨⟨hI.fr, hwt₂, hI.mod.trans hmod_step, le_rfl, hpn, fun h => by omega,
      fun _ hlt => absurd hlt (lt_irrefl _), fun _ _ _ hb => by omega, fun _ _ ha _ => by omega,
      henc.1, henc.2⟩, by omega⟩
  · dsimp only [st']
    rw [ite_eq_right heq_end]
    have henc := mergeStep_eq_enc hv hso hsn hio hin st hI hguard hpn heq_k (st.1 + 1)
      ⟨le_rfl, Or.inl le_rfl⟩
    refine ⟨⟨hI.fr, hwt₂, hI.mod.trans hmod_step, hguard, hpn, fun h => by omega,
      fun _ _ => by omega, fun a b ha hb => ?_, fun a b ha hb => ?_, henc.1, henc.2⟩, by omega⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha'
      · exact hI.lt_old a b ha' (by omega)
      · have : a = poF := Fin.ext ha'
        subst this
        exact heq_k ▸ hsn (Fin.mk_lt_mk.mpr (by omega))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact hI.lt_new a b (by omega) hb'
      · have : b = pnF := Fin.ext hb'
        subst this
        exact heq_k ▸ hso (Fin.mk_lt_mk.mpr (by omega))

private theorem mergeStep_read_fts {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    {st : ℕ × ℕ} (hv : NextPrevMergeValid w e s)
    (hpo : st.1 < e.oldLen) (hpn : st.2 < e.newLen) :
    Memory.FramedTriple w s (readPackedGenProg (((e.oldKeyBase, 0), e.keyBits, w), st.1)) 2 ∅
      (fun r t' => r = readPacked e.oldKeyBase e.keyBits w s.mem st.1 ∧ t' = s) ∧
    Memory.FramedTriple w s (readPackedGenProg (((e.newKeyBase, 0), e.keyBits, w), st.2)) 2 ∅
      (fun r t' => r = readPacked e.newKeyBase e.keyBits w s.mem st.2 ∧ t' = s) ∧
    Memory.FramedTriple w s (readPackedGenProg (((e.oldIdxBase, 0), e.idxBits, w), st.1)) 2 ∅
      (fun r t' => r = readPacked e.oldIdxBase e.idxBits w s.mem st.1 ∧ t' = s) ∧
    Memory.FramedTriple w s (readPackedGenProg (((e.newIdxBase, 0), e.idxBits, w), st.2)) 2 ∅
      (fun r t' => r = readPacked e.newIdxBase e.idxBits w s.mem st.2 ∧ t' = s) :=
  have hbd := hv.bounds
  have ho_pos : 0 < e.oldLen := Nat.zero_lt_of_lt hpo
  have hn_pos : 0 < e.newLen := Nat.zero_lt_of_lt hpn
  ⟨vpReadPacked0 hv.w_pos hpo (hbd.1 ho_pos).1,
   vpReadPacked0 hv.w_pos hpn (hbd.2.1 hn_pos).1,
   vpReadPacked0 hv.w_pos hpo (hbd.1 ho_pos).2,
   vpReadPacked0 hv.w_pos hpn (hbd.2.1 hn_pos).2⟩

private theorem mergeStep_write_fts {w idxo idxn : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    (hv : NextPrevMergeValid w e s) (hwf : Memory.WellFormed w s)
    (hio : idxo < e.len) (hin : idxn < e.len) :
    let s₁ : Memory.State := ⟨writePacked e.nextBase e.ptrBits w s.mem idxo (idxn + 1), s.frontier⟩
    Memory.FramedTriple w s (writePackedGenProg ((((e.nextBase, 0), e.ptrBits, w), idxo), idxn + 1))
      4 e.outReg (fun _ t' => True ∧ t' = s₁) ∧
    Memory.FramedTriple w s₁
      (writePackedGenProg ((((e.prevBase, 0), e.ptrBits, w), idxn), idxo + 1))
      4 e.outReg (fun _ t' => True ∧
        t' = { mem := writePacked e.prevBase e.ptrBits w s₁.mem idxn (idxo + 1),
               frontier := s₁.frontier }) := by
  have hbd := hv.bounds
  have hws₁ : Memory.WellFormed w ⟨writePacked e.nextBase e.ptrBits w s.mem idxo (idxn + 1),
      s.frontier⟩ :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hwf.mem_fits _ _⟩
  exact ⟨vpWritePacked0 hv.w_pos hv.ptrBits_le hio hwf (hv.ptrWords_eq ▸ hbd.2.2.1)
      (fun _ ha => Or.inl (by simpa [NextPrevMergeEnv.nextReg, hv.ptrWords_eq, hv.w_eq] using ha)),
    vpWritePacked0 hv.w_pos hv.ptrBits_le hin hws₁ (hv.ptrWords_eq ▸ hbd.2.2.2)
      (fun _ ha => Or.inr (by simpa [NextPrevMergeEnv.prevReg, hv.ptrWords_eq, hv.w_eq] using ha))⟩

private theorem mergeStep_eq_framed {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩)
    (hko_eq : readPacked e.oldKeyBase e.keyBits w t.mem st.1 = oldKey ⟨st.1, hguard⟩)
    (hkn_eq : readPacked e.newKeyBase e.keyBits w t.mem st.2 = newKey ⟨st.2, hpn⟩)
    (hio_eq : readPacked e.oldIdxBase e.idxBits w t.mem st.1 = (oldIdx ⟨st.1, hguard⟩).val)
    (hin_eq : readPacked e.newIdxBase e.idxBits w t.mem st.2 = (newIdx ⟨st.2, hpn⟩).val) :
    Memory.FramedTriple w t (mergeStepProg (e, st)) 16 e.outReg fun st' t' =>
      MergeInv w e s₀ oldKey newKey oldIdx newIdx st' t' ∧
      (e.oldLen - st'.1) + (e.newLen - st'.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  obtain ⟨hko_ft, hkn_ft, hio_ft, hin_ft⟩ :=
    mergeStep_read_fts (hv.of_frontier hI.fr) hguard hpn
  obtain ⟨hwn_ft, hwp_ft⟩ :=
    mergeStep_write_fts (hv.of_frontier hI.fr) hI.wf (oldIdx poF).isLt (newIdx pnF).isLt
  let t₁ : Memory.State := ⟨writePacked e.nextBase e.ptrBits w t.mem (oldIdx poF).val
    ((newIdx pnF).val + 1), t.frontier⟩
  have hwt₁ : Memory.WellFormed w t₁ :=
    ⟨hI.wf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hI.wf.mem_fits _ _⟩
  unfold mergeStepProg
  dsimp only
  rw [hv.w_eq]
  refine (hko_ft.call (c₂ := 14) (Set.empty_subset _) fun ko tko ⟨hko, htko⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  subst tko
  rw [hko, hko_eq]
  refine hkn_ft.call (c₂ := 12) (Set.empty_subset _) fun kn tkn ⟨hkn, htkn⟩ _ => ?_
  subst tkn
  rw [hkn, hkn_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
  refine hio_ft.call (c₂ := 10) (Set.empty_subset _) fun io tio ⟨hio', htio⟩ _ => ?_
  subst tio
  rw [hio', hio_eq]
  refine hin_ft.call (c₂ := 8) (Set.empty_subset _) fun inew tinew ⟨hinew, htinew⟩ _ => ?_
  subst tinew
  rw [hinew, hin_eq]
  refine hwn_ft.call (c₂ := 4) subset_rfl fun _ t₁' ⟨_, ht₁'⟩ hmod₁ => ?_
  subst ht₁'
  refine hwp_ft.call (c₂ := 0) subset_rfl fun _ t₂' ⟨_, ht₂'⟩ hmod₂ => ?_
  subst ht₂'
  have hwt₂ : Memory.WellFormed w ⟨writePacked e.prevBase e.ptrBits w t₁.mem (newIdx pnF).val
      ((oldIdx poF).val + 1), t.frontier⟩ :=
    ⟨hI.wf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hwt₁.mem_fits _ _⟩
  have hspec := mergeStep_eq_spec hv hso hsn hio hin st hI hguard hpn heq_k
    (hmod₁.trans hmod₂) hwt₂
  by_cases heq_end : st.2 + 1 = e.newLen
  · rw [ite_eq_left heq_end]
    exact Memory.FramedTriple.pure (a := (e.oldLen, st.2 + 1)) (by simpa [heq_end] using hspec)
  · rw [ite_eq_right heq_end]
    exact Memory.FramedTriple.pure (a := (st.1 + 1, st.2 + 1)) (by simpa [heq_end] using hspec)

private theorem mergeStep_spec {w : ℕ} {s₀ : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (ho : ∀ a : Fin e.oldLen,
      readPacked e.oldKeyBase e.keyBits w s₀.mem a.val = oldKey a ∧
      readPacked e.oldIdxBase e.idxBits w s₀.mem a.val = (oldIdx a).val)
    (hn : ∀ b : Fin e.newLen,
      readPacked e.newKeyBase e.keyBits w s₀.mem b.val = newKey b ∧
      readPacked e.newIdxBase e.idxBits w s₀.mem b.val = (newIdx b).val)
    (st : ℕ × ℕ) (t : Memory.State) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) :
    mergeStepSafe w (e, st) t ∧
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (mergeStepProg (e, st))) ∧
    let st' := (Memory.spec 0).clientResult t (mergeStepProg (e, st))
    let t' := (Memory.spec 0).clientState t (mergeStepProg (e, st))
    memoryCost (mergeStepProg (e, st)) t ≤ 16 ∧
    Memory.Modifies e.outReg t t' ∧
    MergeInv w e s₀ oldKey newKey oldIdx newIdx st' t' ∧
    (e.oldLen - st'.1) + (e.newLen - st'.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
  have hn_pos : 0 < e.newLen :=
    Nat.pos_of_ne_zero fun h0 => lt_irrefl _ ((hI.new_zero h0).1 ▸ hguard)
  have ho_pos : 0 < e.oldLen := Nat.zero_lt_of_lt hguard
  have hpn : st.2 < e.newLen := hI.pn_lt hn_pos hguard
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  have hin_t := hv.in_preserved hI.mod
  have hko_eq : readPacked e.oldKeyBase e.keyBits w t.mem st.1 = oldKey poF :=
    (hin_t.1 poF).1.trans (ho poF).1
  have hkn_eq : readPacked e.newKeyBase e.keyBits w t.mem st.2 = newKey pnF :=
    (hin_t.2 pnF).1.trans (hn pnF).1
  have hio_eq : readPacked e.oldIdxBase e.idxBits w t.mem st.1 = (oldIdx poF).val :=
    (hin_t.1 poF).2.trans (ho poF).2
  have hin_eq : readPacked e.newIdxBase e.idxBits w t.mem st.2 = (newIdx pnF).val :=
    (hin_t.2 pnF).2.trans (hn pnF).2
  have hbd := (hv.of_frontier hI.fr).bounds
  have hko_ft := (framedTriple_readPackedGen (base := e.oldKeyBase) (offset := 0) (k := e.keyBits)
    (s := t) (N := e.oldLen) (idx := st.1) hv.w_pos hguard
    (by simpa only [Nat.add_zero] using (hbd.1 ho_pos).1)).mono le_rfl
    fun r t' h => by simpa only [Nat.add_zero] using h
  have hkn_ft := (framedTriple_readPackedGen (base := e.newKeyBase) (offset := 0) (k := e.keyBits)
    (s := t) (N := e.newLen) (idx := st.2) hv.w_pos hpn
    (by simpa only [Nat.add_zero] using (hbd.2.1 hn_pos).1)).mono le_rfl
    fun r t' h => by simpa only [Nat.add_zero] using h
  have hft : Memory.FramedTriple w t (mergeStepProg (e, st)) 16 e.outReg fun st' t' =>
      MergeInv w e s₀ oldKey newKey oldIdx newIdx st' t' ∧
      (e.oldLen - st'.1) + (e.newLen - st'.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
    by_cases hlt_on : oldKey poF < newKey pnF
    · simp only [mergeStepProg, hv.w_eq]
      refine (hko_ft.call (c₂ := 14) (Set.empty_subset _) fun ko tko ⟨hko, htko⟩ _ => ?_).mono
        (by omega) fun _ _ h => h
      subst tko
      rw [hko, hko_eq]
      refine (hkn_ft.call (c₂ := 0) (Set.empty_subset _) fun kn tkn ⟨hkn, htkn⟩ _ => ?_).mono
        (by omega) fun _ _ h => h
      subst tkn
      rw [hkn, hkn_eq, ite_eq_left hlt_on]
      exact .pure (mergeStep_lt_old_spec hso hsn hio hin st hI hguard hpn hlt_on)
    · by_cases hlt_no : newKey pnF < oldKey poF
      · simp only [mergeStepProg, hv.w_eq]
        refine (hko_ft.call (c₂ := 14) (Set.empty_subset _) fun ko tko ⟨hko, htko⟩ _ => ?_).mono
          (by omega) fun _ _ h => h
        subst tko
        rw [hko, hko_eq]
        refine (hkn_ft.call (c₂ := 0) (Set.empty_subset _) fun kn tkn ⟨hkn, htkn⟩ _ => ?_).mono
          (by omega) fun _ _ h => h
        subst tkn
        rw [hkn, hkn_eq, ite_eq_right hlt_on, ite_eq_left hlt_no]
        have hres := mergeStep_lt_new_spec hso hsn hio hin st hI hguard hpn hlt_no
        split_ifs with heq
        · exact .pure (by simpa [heq] using hres)
        · exact .pure (by simpa [heq] using hres)
      · dsimp only [poF, pnF] at hlt_on hlt_no
        exact mergeStep_eq_framed hv hso hsn hio hin st hI hguard hpn (by omega)
          hko_eq hkn_eq hio_eq hin_eq
  have ⟨hv_h, hc_le, hm_h, hp_h⟩ := framedTriple_iff_realization.mp hft
  exact ⟨⟨hv.of_frontier hI.fr, hguard, hpn, hio_eq ▸ (oldIdx poF).isLt,
    hin_eq ▸ (newIdx pnF).isLt⟩, hv_h, hc_le, hm_h, hp_h⟩

private theorem merge_final_eq {oldLen newLen len : ℕ}
    {oldKey : Fin oldLen → ℕ} {newKey : Fin newLen → ℕ}
    {oldIdx : Fin oldLen → Fin len} {newIdx : Fin newLen → Fin len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    {pn : ℕ} (hlt : ∀ (a : Fin oldLen) (b : Fin newLen), pn ≤ b.val → oldKey a < newKey b) :
    mergeNF oldKey newKey oldIdx newIdx oldLen pn =
      mergeNF oldKey newKey oldIdx newIdx oldLen newLen ∧
    mergePF oldKey newKey oldIdx newIdx oldLen pn =
      mergePF oldKey newKey oldIdx newIdx oldLen newLen := by
  refine ⟨funext fun i => option_eq_of_some_iff fun j => ?_,
      funext fun j => option_eq_of_some_iff fun i => ?_⟩
  · rw [mergeNF_iff hsn hio, mergeNF_iff hsn hio]
    refine ⟨fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, b.isLt, hi, hj, hk⟩,
      fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, ?_, hi, hj, hk⟩⟩
    by_contra hge
    exact absurd hk (ne_of_lt (hlt a b (by omega)))
  · rw [mergePF_iff hso hin, mergePF_iff hso hin]
    refine ⟨fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, b.isLt, hi, hj, hk⟩,
      fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, ?_, hi, hj, hk⟩⟩
    by_contra hge
    exact absurd hk (ne_of_lt (hlt a b (by omega)))

private theorem buildNextPrevMerge_init_inv {w : ℕ} {s₀ : Memory.State} {e : NextPrevMergeEnv}
    {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hwf : Memory.WellFormed w s₀) (hv : NextPrevMergeValid w e s₀) :
    let s₁ := (Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords)
    let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg e.prevBase 0 e.ptrWords)
    let po0 := if e.newLen = 0 then e.oldLen else 0
    Memory.FramedTriple w s₀ (fillConstProg e.nextBase 0 e.ptrWords) e.ptrWords e.outReg
      (fun _ t => t = s₁) ∧
    Memory.FramedTriple w s₁ (fillConstProg e.prevBase 0 e.ptrWords) e.ptrWords e.outReg
      (fun _ t => t = s₂) ∧
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (po0, 0) s₂ := by
  have hbd := hv.bounds
  have hfit_pw : Fits w e.ptrWords := hwf.frontier_fits.of_le (by omega)
  have hfn := fillConstProg_spec hwf (Nat.two_pow_pos w) hfit_pw hbd.2.2.1
  obtain ⟨_, s₁, _, hs₁, hfn_eq, hmod₁, hfr₁, hwf₁, hzero₁⟩ := Memory.FramedTriple.exists_eq hfn
  have hfp := fillConstProg_spec hwf₁ (Nat.two_pow_pos w) hfit_pw (hfr₁ ▸ hbd.2.2.2)
  obtain ⟨_, s₂, _, hs₂, hfp_eq, hmod₂, hfr₂, hwf₂, hzero₂⟩ := Memory.FramedTriple.exists_eq hfp
  let po0 := if e.newLen = 0 then e.oldLen else 0
  have hmod₀₂ : Memory.Modifies e.outReg s₀ s₂ :=
    (hmod₁.mono (fun x hx => Or.inl (by simpa [NextPrevMergeEnv.nextReg] using hx))).trans
      (hmod₂.mono (fun x hx => Or.inr (by simpa [NextPrevMergeEnv.prevReg] using hx)))
  have henc_zero (base : ℕ) (f : Fin e.len → Option (Fin e.len))
      (hnone : ∀ i, f i = none) (hz : ∀ k < e.ptrWords, s₂.mem (base + k) = 0) :
      EncPtrs base e.ptrBits w e.len f s₂.mem := fun i => by
    have hlt := wordOffset_add_one_lt_packedWords (N := e.len) (k := e.ptrBits) hv.w_pos i.isLt
    rw [← hv.ptrWords_eq] at hlt
    rw [hnone i, readPacked_zero (hz _ (by omega)) (hz _ (by omega))]
    rfl
  have hzero_n := henc_zero e.nextBase (mergeNF oldKey newKey oldIdx newIdx po0 0)
    (fun i => by
      dsimp only [mergeNF]
      split_ifs with h
      · exact absurd h.choose_spec.choose_spec.2.1 (Nat.not_lt_zero _)
      · rfl)
    fun k hk =>
      (hmod₂.mem_eq_of_disjoint hv.disj_out.symm
        (hfr₁ ▸ hv.all_lt _ (Or.inr (Or.inl (by simpa [NextPrevMergeEnv.nextReg] using hk))))
        (by simpa [NextPrevMergeEnv.nextReg] using hk)).trans (hzero₁ _ hk)
  have hzero_p := henc_zero e.prevBase (mergePF oldKey newKey oldIdx newIdx po0 0)
    (fun i => by
      dsimp only [mergePF]
      split_ifs with h
      · exact absurd h.choose_spec.choose_spec.2.1 (Nat.not_lt_zero _)
      · rfl)
    hzero₂
  refine ⟨?_, ?_, hs₁ ▸ hs₂ ▸ hfr₂.trans hfr₁, hs₁ ▸ hs₂ ▸ hwf₂,
    hs₁ ▸ hs₂ ▸ hmod₀₂, (by
      dsimp [po0]
      split_ifs <;> omega), Nat.zero_le _, fun h => ⟨by simp [h], rfl⟩,
    fun h _ => h,
    fun a b ha _ => by
      dsimp [po0] at ha
      split_ifs at ha
      · exact absurd b.isLt (by omega)
      · omega,
    fun _ _ _ hb => absurd hb (Nat.not_lt_zero _), hs₁ ▸ hs₂ ▸ hzero_n, hs₁ ▸ hs₂ ▸ hzero_p⟩
  · exact hfn_eq.weaken (fun x hx => Or.inl (by simpa [NextPrevMergeEnv.nextReg] using hx))
      fun _ t ⟨_, ht⟩ _ => ht.trans hs₁.symm
  · rw [hs₁]
    exact hfp_eq.weaken (fun x hx => Or.inr (by simpa [NextPrevMergeEnv.prevReg] using hx))
      fun _ t ⟨_, ht⟩ _ => ht.trans hs₂.symm

/-- Framed correctness-and-cost triple for `buildNextPrevMergeProg`. -/
theorem buildNextPrevMergeProg_framedTriple {w : ℕ} {s₀ : Memory.State}
    {e : NextPrevMergeEnv} {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hwf : Memory.WellFormed w s₀) (hv : NextPrevMergeValid w e s₀)
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (ho : ∀ a : Fin e.oldLen,
      readPacked e.oldKeyBase e.keyBits w s₀.mem a.val = oldKey a ∧
      readPacked e.oldIdxBase e.idxBits w s₀.mem a.val = (oldIdx a).val)
    (hn : ∀ b : Fin e.newLen,
      readPacked e.newKeyBase e.keyBits w s₀.mem b.val = newKey b ∧
      readPacked e.newIdxBase e.idxBits w s₀.mem b.val = (newIdx b).val) :
    Memory.FramedTriple w s₀ (buildNextPrevMergeProg e)
      (2 * e.ptrWords + 16 * (e.oldLen + e.newLen)) e.outReg fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧
        ∃ nF pF : Fin e.len → Option (Fin e.len), ValPermGraph e.len nF pF ∧
          (∀ i j, nF i = some j ↔
            ∃ a b, oldIdx a = i ∧ newIdx b = j ∧ oldKey a = newKey b) ∧
          EncPtrs e.nextBase e.ptrBits w e.len nF t.mem ∧
          EncPtrs e.prevBase e.ptrBits w e.len pF t.mem := by
  classical
  obtain ⟨hft₁, hft₂, hI0⟩ := buildNextPrevMerge_init_inv (oldKey := oldKey) (newKey := newKey)
    (oldIdx := oldIdx) (newIdx := newIdx) hwf hv
  let s₁ := (Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords)
  let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg e.prevBase 0 e.ptrWords)
  let po0 := if e.newLen = 0 then e.oldLen else 0
  let nF := mergeNF oldKey newKey oldIdx newIdx e.oldLen e.newLen
  let pF := mergePF oldKey newKey oldIdx newIdx e.oldLen e.newLen
  have hbw := boundedWhile_potential_spec (fun e st => st.1 < e.oldLen) mergeStepProg mergeStepSafe
    w e 16 (MergeInv w e s₀ oldKey newKey oldIdx newIdx)
    (fun st _ => (e.oldLen - st.1) + (e.newLen - st.2)) (fun _ _ => 0) e.outReg
    (fun st _ _ hr => by
      simp only [Nat.add_eq_zero_iff] at hr
      omega)
    (fun st t hI hg => by
      obtain ⟨hs, hv_s, hc_s, hm_s, hI', hdrop⟩ :=
        mergeStep_spec hv hso hsn hio hin ho hn st t hI hg
      exact ⟨hs, hv_s, by omega, hm_s, hI', hdrop⟩)
    (e.oldLen + e.newLen) (po0, 0) s₂ hI0 (by omega)
  obtain ⟨_, hvw, hstop, hIf, hmodw, hcostw⟩ := hbw
  have hbw_ft : Memory.FramedTriple w s₂
      (boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e (e.oldLen + e.newLen) (po0, 0))
      (16 * (e.oldLen + e.newLen)) e.outReg fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧
        ∃ nF' pF' : Fin e.len → Option (Fin e.len), ValPermGraph e.len nF' pF' ∧
          (∀ i j, nF' i = some j ↔ ∃ a b, oldIdx a = i ∧ newIdx b = j ∧ oldKey a = newKey b) ∧
          EncPtrs e.nextBase e.ptrBits w e.len nF' t.mem ∧
          EncPtrs e.prevBase e.ptrBits w e.len pF' t.mem := by
    refine framedTriple_iff_realization.mpr
      ⟨hvw, hcostw.trans ((Nat.zero_add _).symm ▸ Nat.mul_le_mul_left 16 (by omega)), hmodw, ?_⟩
    have hpo_eq : ((Memory.spec 0).clientResult s₂ (boundedWhile (fun e st => st.1 < e.oldLen)
        mergeStepProg e (e.oldLen + e.newLen) (po0, 0))).1 = e.oldLen := by
      have := hIf.po_le
      omega
    obtain ⟨hn_eq, hp_eq⟩ := merge_final_eq hso hsn hio hin fun a b hb =>
      hIf.lt_old a b (hpo_eq.symm ▸ a.isLt) hb
    refine ⟨⟨hIf.fr, hIf.wf⟩, nF, pF, ⟨fun i j => ?_⟩, fun i j => ?_, ?_, ?_⟩
    · rw [mergeNF_iff hsn hio, mergePF_iff hso hin]
    · rw [mergeNF_iff hsn hio]
      exact ⟨fun ⟨a, b, _, _, hi, hj, hk⟩ => ⟨a, b, hi, hj, hk⟩,
        fun ⟨a, b, hi, hj, hk⟩ => ⟨a, b, a.isLt, b.isLt, hi, hj, hk⟩⟩
    · simpa [nF, hpo_eq, hn_eq] using hIf.next_enc
    · simpa [pF, hpo_eq, hp_eq] using hIf.prev_enc
  unfold buildNextPrevMergeProg
  dsimp only
  refine (hft₁.call (c₂ := e.ptrWords + 16 * (e.oldLen + e.newLen)) subset_rfl
    fun _ t₁ ht₁ _ => ?_).mono (by omega) fun _ _ h => h
  subst ht₁
  refine hft₂.call (c₂ := 16 * (e.oldLen + e.newLen)) subset_rfl fun _ t₂ ht₂ _ => ?_
  subst ht₂
  exact hbw_ft.call (c₂ := 0) subset_rfl fun _ t h _ => Memory.FramedTriple.pure (a := ()) h

private theorem realizes_mergeStepProg :
    Realizes .exact mergeStepProg WordEncoding.encode WordEncoding.encode mergeStepSafe
      (fun _ _ => 0) := by
  unfold mergeStepProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨e, po, pn⟩
    dsimp only at *
    obtain ⟨hv, hpo, hpn, hio, hin⟩ := h
    have hw := hv.w_eq
    have hbd := hv.bounds
    have ho_pos : 0 < e.oldLen := Nat.zero_lt_of_lt hpo
    have hn_pos : 0 < e.newLen := Nat.zero_lt_of_lt hpn
    have hfit_len : Fits w e.len := hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.ptrBits_le)
    have hcs_rw (base off k len idx) (t : Memory.State) :
        (Memory.spec 0).clientState t (readPackedProg base off k len idx) = t := rfl
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    simp only [hcs_rw] at *
    rw [hw] at *
    first
    | exact hfit_len.of_le ((Nat.succ_le_of_lt hpo).trans hv.oldLen_le)
    | exact hfit_len.of_le ((Nat.succ_le_of_lt hpn).trans hv.newLen_le)
    | exact ⟨e.oldLen, rfl, hv.w_pos, hv.keyBits_le, hpo, hmem.frontier_fits.of_le (hbd.1 ho_pos).1⟩
    | exact ⟨e.newLen, rfl, hv.w_pos, hv.keyBits_le, hpn,
        hmem.frontier_fits.of_le (hbd.2.1 hn_pos).1⟩
    | exact ⟨e.oldLen, rfl, hv.w_pos, hv.idxBits_le, hpo, hmem.frontier_fits.of_le (hbd.1 ho_pos).2⟩
    | exact ⟨e.newLen, rfl, hv.w_pos, hv.idxBits_le, hpn,
        hmem.frontier_fits.of_le (hbd.2.1 hn_pos).2⟩
    | exact ⟨e.len, rfl, hv.w_pos, hv.ptrBits_le, hin,
        hmem.frontier_fits.of_le (by
          rw [← hv.ptrWords_eq]
          exact hbd.2.2.2)⟩
    | exact ⟨e.len, rfl, hv.w_pos, hv.ptrBits_le, hio,
        hmem.frontier_fits.of_le (by
          rw [← hv.ptrWords_eq]
          exact hbd.2.2.1)⟩
    | exact hfit_len.of_le (Nat.succ_le_of_lt hio)
    | exact hfit_len.of_le (Nat.succ_le_of_lt hin)

private theorem mergeStep_preserves_ft {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    {st : ℕ × ℕ} (hsafe : mergeStepSafe w (e, st) s) (hwf : Memory.WellFormed w s) :
    Memory.FramedTriple w s (mergeStepProg (e, st)) 16 e.outReg fun st' s' =>
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      st'.1 ≤ e.oldLen ∧ st'.2 ≤ e.newLen ∧ (st'.1 < e.oldLen → st'.2 < e.newLen) ∧
      (e.oldLen - st'.1) + (e.newLen - st'.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
  obtain ⟨hv, hpo, hpn, hio, hin⟩ := hsafe
  dsimp only at hv hpo hpn hio hin
  obtain ⟨hko_ft, hkn_ft, hio_ft, hin_ft⟩ := mergeStep_read_fts hv hpo hpn
  simp only [mergeStepProg]
  rw [hv.w_eq]
  refine (hko_ft.call (c₂ := 14) (Set.empty_subset _) fun _ t₁ ⟨hko_eq, ht₁⟩ _ => ?_).mono
    (c' := 16) le_rfl fun _ _ h => h
  rw [hko_eq, ht₁]
  refine hkn_ft.call (c₂ := 12) (Set.empty_subset _) fun _ t₂ ⟨hkn_eq, ht₂⟩ _ => ?_
  rw [hkn_eq, ht₂]
  by_cases hlt_on : readPacked e.oldKeyBase e.keyBits w s.mem st.1 <
      readPacked e.newKeyBase e.keyBits w s.mem st.2
  · rw [ite_eq_left hlt_on]
    exact Memory.FramedTriple.pure (a := (st.1 + 1, st.2))
      ⟨rfl, hwf, by omega, hpn.le, fun _ => hpn, by omega⟩
  · rw [ite_eq_right hlt_on]
    by_cases hlt_no : readPacked e.newKeyBase e.keyBits w s.mem st.2 <
        readPacked e.oldKeyBase e.keyBits w s.mem st.1
    · rw [ite_eq_left hlt_no]
      split_ifs <;> exact Memory.FramedTriple.pure (a := _)
        ⟨rfl, hwf, by omega, by omega, fun h => by omega, by omega⟩
    · rw [ite_eq_right hlt_no]
      refine hio_ft.call (c₂ := 10) (Set.empty_subset _) fun _ t₃ ⟨hio_eq, ht₃⟩ _ => ?_
      rw [hio_eq, ht₃]
      refine hin_ft.call (c₂ := 8) (Set.empty_subset _) fun _ t₄ ⟨hin_eq, ht₄⟩ _ => ?_
      rw [hin_eq, ht₄]
      obtain ⟨hwn_ft, hwp_ft⟩ := mergeStep_write_fts hv hwf hio hin
      let s₁ : Memory.State := ⟨writePacked e.nextBase e.ptrBits w s.mem
        (readPacked e.oldIdxBase e.idxBits w s.mem st.1)
        (readPacked e.newIdxBase e.idxBits w s.mem st.2 + 1), s.frontier⟩
      have hws₁ : Memory.WellFormed w s₁ :=
        ⟨hwf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hwf.mem_fits _ _⟩
      refine hwn_ft.call (c₂ := 4) subset_rfl fun _ t₁ ⟨_, ht₁⟩ _ => ?_
      subst ht₁
      refine hwp_ft.call (c₂ := 0) subset_rfl fun _ t₂ ⟨_, ht₂⟩ _ => ?_
      subst ht₂
      split_ifs <;> exact Memory.FramedTriple.pure (a := _)
        ⟨rfl, ⟨hwf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hws₁.mem_fits _ _⟩,
          by omega, by omega, fun h => by omega, by omega⟩

private theorem mergeStep_whileSafe {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hpre : BuildNextPrevMergePre w e s) :
    whileSafe (fun e st => st.1 < e.oldLen) mergeStepProg mergeStepSafe w e
      (e.oldLen + e.newLen) (if e.newLen = 0 then e.oldLen else 0, 0) s := by
  obtain ⟨hv, hio0, hin0⟩ := hpre
  let inv (st : ℕ × ℕ) (t : Memory.State) : Prop :=
    NextPrevMergeValid w e t ∧ Memory.WellFormed w t ∧ st.1 ≤ e.oldLen ∧ st.2 ≤ e.newLen ∧
    (e.newLen = 0 → st.1 = e.oldLen) ∧ (0 < e.newLen → st.1 < e.oldLen → st.2 < e.newLen) ∧
    (∀ a < e.oldLen, readPacked e.oldIdxBase e.idxBits w t.mem a < e.len) ∧
    (∀ b < e.newLen, readPacked e.newIdxBase e.idxBits w t.mem b < e.len)
  have hzero : ∀ st t, inv st t → (e.oldLen - st.1) + (e.newLen - st.2) = 0 →
      ¬ st.1 < e.oldLen := fun st _ _ hr => by omega
  have hstep : ∀ st t, inv st t → st.1 < e.oldLen →
      mergeStepSafe w (e, st) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (mergeStepProg (e, st))) ∧
      let st' := (Memory.spec 0).clientResult t (mergeStepProg (e, st))
      let t' := (Memory.spec 0).clientState t (mergeStepProg (e, st))
      memoryCost (mergeStepProg (e, st)) t + 0 ≤ 0 + 16 ∧
      Memory.Modifies e.outReg t t' ∧ inv st' t' ∧
      (e.oldLen - st'.1) + (e.newLen - st'.2) < (e.oldLen - st.1) + (e.newLen - st.2) := by
    intro st t ⟨hv_t, hwt, hpo_le, hpn_le, h0_t, hpos_t, hio_t, hin_t⟩ hg
    have hn_pos : 0 < e.newLen := by
      by_contra h0
      exact absurd (h0_t (by omega) ▸ hg) (lt_irrefl _)
    have hpn := hpos_t hn_pos hg
    have hsafe : mergeStepSafe w (e, st) t := ⟨hv_t, hg, hpn, hio_t st.1 hg, hin_t st.2 hpn⟩
    obtain ⟨hv_h, hc_le, hmod', hfr', hwt', hpo', hpn', hpos', hdrop⟩ :=
      framedTriple_iff_realization.mp (mergeStep_preserves_ft hsafe hwt)
    refine ⟨hsafe, hv_h, by omega, hmod', ⟨hv_t.of_frontier hfr', hwt', hpo', hpn',
      fun h0 => by omega, fun _ => hpos', fun a ha => ?_, fun b hb => ?_⟩, hdrop⟩
    · have := (hv_t.in_preserved hmod').1 ⟨a, ha⟩
      simpa [this.2] using hio_t a ha
    · have := (hv_t.in_preserved hmod').2 ⟨b, hb⟩
      simpa [this.2] using hin_t b hb
  exact (boundedWhile_potential_spec (fun e st => st.1 < e.oldLen) mergeStepProg mergeStepSafe
    w e 16 inv (fun st _ => (e.oldLen - st.1) + (e.newLen - st.2)) (fun _ _ => 0) e.outReg
    hzero hstep (e.oldLen + e.newLen) (if e.newLen = 0 then e.oldLen else 0, 0) s
    ⟨hv, hwf, by split_ifs <;> omega, Nat.zero_le _, fun h0 => by simp [h0],
      fun hn0 _ => hn0, hio0, hin0⟩ (by omega)).1

private theorem buildNextPrevMerge_po0_realizes :
    Realizes .exact
      (fun e : NextPrevMergeEnv =>
        (pure (if e.newLen = 0 then e.oldLen else 0, 0) : Memory.Prog (ℕ × ℕ)))
      encNextPrevMergeEnv WordEncoding.encode
      (fun w e _ => Fits w e.oldLen) (fun _ _ => 0) := by
  have hz := vp_pureZero encNextPrevMergeEnv
  have h0 : Realizes .exact
      (fun _ : NextPrevMergeEnv × ℕ => (pure (0, 0) : Memory.Prog (ℕ × ℕ)))
      (appendWords encNextPrevMergeEnv wordWords) WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
    realize
  have h1 : Realizes .exact
      (fun p : NextPrevMergeEnv × ℕ => (pure (p.1.oldLen, 0) : Memory.Prog (ℕ × ℕ)))
      (appendWords encNextPrevMergeEnv wordWords) WordEncoding.encode
      (fun w p _ => Fits w p.1.oldLen) (fun _ _ => 0) := by
    realize
  have hbr := vp_branch₀ (enc := appendWords encNextPrevMergeEnv wordWords)
    (Fin.castAdd 1 9) (Fin.natAdd 14 0) h1 h0
  have h9 (p : NextPrevMergeEnv × ℕ) :
      (appendWords encNextPrevMergeEnv wordWords) p (Fin.castAdd 1 9) = p.1.newLen := rfl
  have h14 (p : NextPrevMergeEnv × ℕ) :
      (appendWords encNextPrevMergeEnv wordWords) p (Fin.natAdd 14 0) = p.2 := rfl
  refine ((hz.bind₀ hbr).congr fun e => by
    dsimp only
    simp only [PFunctor.FreeM.bind_eq_bind, h9, h14, pure_bind]
    split_ifs <;> rfl).consequence (fun w e s _ _ h => ?_) (fun _ _ => le_rfl)
  refine ⟨trivial, ?_⟩
  have hres0 : (Memory.spec 0).clientResult s (pure 0) = 0 := rfl
  simp only [hres0, h9, h14] at h ⊢
  split_ifs at h ⊢
  · exact h

/-- Uniform exact-basis realization of `buildNextPrevMergeProg`. -/
theorem realizes_buildNextPrevMergeProg :
    Realizes .exact buildNextPrevMergeProg WordEncoding.encode WordEncoding.encode
      BuildNextPrevMergePre (fun _ _ => 0) := by
  have hm_pos : ∀ x s, 1 ≤ memoryCost (mergeStepProg x) s := fun x s => by
    unfold mergeStepProg
    simp only [readPackedGenProg, memoryCost_bind', memoryCost_readPackedProg]
    omega
  have hprog_eq : buildNextPrevMergeProg = (fun e => do
      fillConstProg e.nextBase 0 e.ptrWords
      fillConstProg e.prevBase 0 e.ptrWords
      let po0 ← (pure (if e.newLen = 0 then e.oldLen else 0, 0) : Memory.Prog (ℕ × ℕ))
      let _ ← boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e
        (e.oldLen + e.newLen) po0
      pure ()) := by
    funext e
    unfold buildNextPrevMergeProg
    simp [pure_bind]
  rw [hprog_eq]
  realize [realizes_fillConstProg, buildNextPrevMerge_po0_realizes, realizes_mergeStepProg]
  all_goals
    obtain ⟨hv, hio, hin⟩ := h
    have hbd := hv.bounds
    have hfit_pw : Fits w d.ptrWords := hmem.frontier_fits.of_le (by omega)
    have hfit_len : Fits w d.len := hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.ptrBits_le)
    have hfn := fillConstProg_spec hmem (Nat.two_pow_pos w) hfit_pw hbd.2.2.1
    obtain ⟨_, s₁, _, hs₁, _, hmod₁, hfr₁, hwf₁, _⟩ := Memory.FramedTriple.exists_eq hfn
    have hfp := fillConstProg_spec hwf₁ (Nat.two_pow_pos w) hfit_pw (by
      rw [hfr₁]
      exact hbd.2.2.2)
    obtain ⟨_, s₂, _, hs₂, _, hmod₂, hfr₂, hwf₂, _⟩ := Memory.FramedTriple.exists_eq hfp
    have hmod₀₂ : Memory.Modifies d.outReg s s₂ :=
      (hmod₁.mono (fun x hx => Or.inl (by simpa [NextPrevMergeEnv.nextReg] using hx))).trans
        (hmod₂.mono (fun x hx => Or.inr (by simpa [NextPrevMergeEnv.prevReg] using hx)))
    first
    | exact hbd.2.2.1
    | exact hs₁ ▸ hfr₁ ▸ hbd.2.2.2
    | (intro _
       rw [hs₁, hs₂]
       exact whileSafe_imp (safe' := fun w x s => mergeStepSafe w (d, x.2.1, x.2.2) s)
         _ _ (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ hs => hs)
         (mergeStep_whileSafe hwf₂ ⟨hv.of_frontier (hfr₂.trans hfr₁),
           fun a ha => by simpa [(hv.in_preserved hmod₀₂).1 ⟨a, ha⟩ |>.2] using hio a ha,
           fun b hb => by simpa [(hv.in_preserved hmod₀₂).2 ⟨b, hb⟩ |>.2] using hin b hb⟩))

end Cslib.DataStructure.Dictionary.WordRAM

end
