/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.RecordData
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Program
public import CslibFrontier.Algorithms.WordRAM.NatLog
public import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp

/-!
# Calling a queried product from an actual prepared record

The low 64 producer registers are retained. Register 64 selects an actual record ordinal;
the native code computes its stride, reads its six words and places the original raw matrices
and interleaved query coordinates at the actual producer heap end. The complete callable
product occupies a separate 163-register bank. Its existing matrix-input code, not this adapter,
performs raw-zero/one to canonical-signed doubling.

The logarithm is computed by `NatLog.program`. Under `D=4^m`, dividing its binary result by two
recovers `m` exactly. No layout, logarithm, execution or solver certificate is a runtime input.
This module defines the adapter stages (`readRecord`, `logarithm`, `writeHeader`, `copyInputs`,
`invoke`, `prepare`, `program`) and proves the execution lemmas for record decoding, depth
recovery, header stores, and native array copying.

## Main definitions

* `RecordProduct.readRecord`, `RecordProduct.logarithm`, `RecordProduct.writeHeader`:
  record descriptor load, binary logarithm recovery, and five-word header writer.
* `RecordProduct.copy`, `RecordProduct.copyInputs`: relocated native array-copy stage.
* `RecordProduct.invoke`, `RecordProduct.prepare`, `RecordProduct.program`:
  callee invocation, preparation prefix, and complete per-record product program.

## Main results

* `RecordProduct.program_fixed`: fixed finite code size and physical-width independence.
* `RecordProduct.exec_logarithm`, `RecordProduct.exec_readRecord`: charged depth recovery and
  six-word record descriptor load.
* `RecordProduct.exec_writeHeader`: fifteen-instruction five-word header write.
* `RecordProduct.exec_copy`, `RecordProduct.exec_copyInputs`: relocated array copy and three-span
  original-input copy execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

namespace Reg

/-- Actual record ordinal supplied by the outer caller. -/
abbrev ordinal : Fin 320 := 64
/-- Absolute result pointer. -/
abbrev result : Fin 320 := 65
/-- Actual producer heap end, and the callee's local-memory base. -/
abbrev base : Fin 320 := 66
/-- Original padded middle dimension. -/
abbrev dimension : Fin 320 := 67
/-- Original outer dimension. -/
abbrev size : Fin 320 := 68
/-- Computed selected record pointer. -/
abbrev record : Fin 320 := 69
/-- Loaded residue and piece metadata, retained without reinterpreting them. -/
abbrev rho : Fin 320 := 70
/-- Loaded piece index. -/
abbrev piece : Fin 320 := 71
/-- Loaded interleaved query pointer. -/
abbrev queries : Fin 320 := 72
/-- Loaded number of query occurrences. -/
abbrev count : Fin 320 := 73
/-- Loaded left-matrix pointer. -/
abbrev left : Fin 320 := 74
/-- Loaded right-matrix pointer. -/
abbrev right : Fin 320 := 75
/-- Computed size of either matrix block. -/
abbrev area : Fin 320 := 76
/-- Computed combined matrix-block length. -/
abbrev twiceArea : Fin 320 := 77
/-- Recovered inner depth. -/
abbrev depth : Fin 320 := 78
/-- Computed tensor level, nineteen times the inner depth. -/
abbrev level : Fin 320 := 79
/-- Computed original callee payload length. -/
abbrev payloadLength : Fin 320 := 80
/-- Constant one. -/
abbrev one : Fin 320 := 81
/-- Constant two. -/
abbrev two : Fin 320 := 82
/-- Record header length. -/
abbrev six : Fin 320 := 83
/-- Tensor-level multiplier. -/
abbrev nineteen : Fin 320 := 84
/-- Original callee scalar header length. -/
abbrev four : Fin 320 := 85
/-- Adapter address scratch. -/
abbrev address : Fin 320 := 86
/-- Temporary source pointer, also the logarithm input. -/
abbrev source : Fin 320 := 96
/-- Temporary destination pointer, also the logarithm result. -/
abbrev destination : Fin 320 := 97
/-- Temporary copy length. -/
abbrev length : Fin 320 := 98

end Reg

/-- The logarithm and copy routines share an adapter-local temporary register bank. -/
@[expose] def logBank (i : Fin 4) : Fin 320 := ⟨96 + i.val, by omega⟩
/-- All seven registers of the real array-copy routine are relocated together. -/
@[expose] def copyBank (i : Fin 7) : Fin 320 := ⟨96 + i.val, by omega⟩
/-- The complete callable product bank is disjoint from producer and adapter registers. -/
@[expose] def calleeBank (i : Fin 163) : Fin 320 := ⟨128 + i.val, by omega⟩

/-- Compute the record pointer and read every actual descriptor field. -/
@[expose] def readRecord : Code .standard 320 :=
  let output : Fin 320 := 39
  let heap : Fin 320 := 42
  ram[ Reg.one ← #1; Reg.two ← #2; Reg.six ← #6; Reg.nineteen ← #19; Reg.four ← #4;
    Reg.address ← #1; Reg.dimension ← *Reg.address;
    Reg.address ← #3; Reg.size ← *Reg.address;
    Reg.area ← Reg.size * Reg.dimension; Reg.twiceArea ← Reg.area + Reg.area;
    Reg.address ← Reg.twiceArea + Reg.six; Reg.address ← Reg.ordinal * Reg.address;
    Reg.record ← output + Reg.address; Reg.base ← heap;
    Reg.address ← Reg.record; Reg.rho ← *Reg.address;
    Reg.address ← Reg.address + Reg.one; Reg.piece ← *Reg.address;
    Reg.address ← Reg.address + Reg.one; Reg.queries ← *Reg.address;
    Reg.address ← Reg.address + Reg.one; Reg.count ← *Reg.address;
    Reg.address ← Reg.address + Reg.one; Reg.left ← *Reg.address;
    Reg.address ← Reg.address + Reg.one; Reg.right ← *Reg.address;
    Reg.source ← Reg.dimension ]

/-- Recover the exact power-of-four exponent with the existing charged binary logarithm. -/
@[expose] def logarithm : Code .standard 320 := NatLog.program.rename logBank

/-- Write the complete original local input header, including its length word. -/
@[expose] def writeHeader : Code .standard 320 := ram[
  Reg.depth ← Reg.destination / Reg.two;
  Reg.level ← Reg.depth * Reg.nineteen;
  Reg.payloadLength ← Reg.twiceArea + Reg.count;
  Reg.payloadLength ← Reg.payloadLength + Reg.count;
  Reg.payloadLength ← Reg.payloadLength + Reg.four;
  Reg.address ← Reg.base; *Reg.address ← Reg.payloadLength;
  Reg.address ← Reg.address + Reg.one; *Reg.address ← Reg.level;
  Reg.address ← Reg.address + Reg.one; *Reg.address ← Reg.depth;
  Reg.address ← Reg.address + Reg.one; *Reg.address ← Reg.size;
  Reg.address ← Reg.address + Reg.one; *Reg.address ← Reg.count ]

/-- Deliver real source and destination pointers for the left-matrix copy. -/
@[expose] def deliverLeft : Code .standard 320 := ram[
  Reg.source ← Reg.left; Reg.address ← #5;
  Reg.destination ← Reg.base + Reg.address; Reg.length ← Reg.area ]

/-- The right block follows the left destination block. -/
@[expose] def deliverRight : Code .standard 320 := ram[
  Reg.source ← Reg.right; Reg.destination ← Reg.destination + Reg.area ]

/-- Preserve each query occurrence's two original raw coordinates, in its original order. -/
@[expose] def deliverQueries : Code .standard 320 := ram[
  Reg.source ← Reg.queries; Reg.destination ← Reg.destination + Reg.area;
  Reg.length ← Reg.count + Reg.count ]

/-- Real copying, with every address calculation, load/store and loop instruction charged. -/
@[expose] def copy : Code .standard 320 := ArrayCopy.program.rename copyBank

/-- Three actual copies; no catalogue or virtual-window snapshot is made. -/
@[expose] def copyInputs : Code .standard 320 :=
  .seq deliverLeft <| .seq copy <| .seq deliverRight <| .seq copy <|
    .seq deliverQueries copy

/-- Runtime memory rebasing is provided by the callee; renaming moves only its registers. -/
@[expose] def invoke : Code .standard 320 :=
  .seq (.op (.copy (calleeBank CallableProduct.Reg.base) Reg.base)) <|
    .seq (CallableProduct.program.rename calleeBank)
      (.op (.copy Reg.result (calleeBank CallableProduct.Reg.result)))

/-- Runtime preparation prefix, useful for admitted decoder/copy tests without the full solver. -/
@[expose] def prepare : Code .standard 320 :=
  .seq readRecord <| .seq logarithm <| .seq writeHeader copyInputs

/-- One selected actual producer record, including all copying and the complete native callee. -/
@[expose] def program : Code .standard 320 := .seq prepare invoke

/-- One fixed finite native program, independent of dimensions, record ordinal and word width. -/
theorem program_fixed : program.size ≤ 131584 ∧ ¬program.ReadsWidth :=
  ⟨by decide +kernel, Code.not_readsWidth_of_readsWidthBool rfl⟩

/-- The actual binary logarithm recovers twice the power-of-four exponent. -/
private theorem log_two_four_pow (m : ℕ) : Nat.log 2 (4 ^ m) = 2 * m := by
  rw [show 4 ^ m = 2 ^ (2 * m) by rw [Nat.pow_mul], Nat.log_pow (by decide)]

private theorem logBank_injective : Function.Injective logBank := by
  intro i j h
  apply Fin.ext
  simpa only [logBank, Nat.add_left_cancel_iff] using congrArg Fin.val h

private theorem log_preserves : ∀ i : Fin 320,
    i.val < 96 ∨ 100 ≤ i.val → logarithm.Preserves i := by decide +kernel

/-- The computed logarithm is read from the actual existing loop, with no logarithm input
certificate. Its charge is `8m+5` at a power of four. -/
theorem exec_logarithm {W m : ℕ} (x : Data 320)
    (hD : x.regs Reg.source = 4 ^ m) (hfit : Fits W (4 ^ m + 2 * m + 3)) :
    ∃ y, ExecWithin W logarithm x y (8 * m + 5) ∧
      y.regs Reg.destination = 2 * m ∧ y.mem = x.mem ∧
      ∀ i : Fin 320, i.val < 96 ∨ 100 ≤ i.val → y.regs i = x.regs i := by
  have harg : x.regs (logBank NatLog.arg) = 4 ^ m := hD
  have hlog : Nat.log 2 (x.regs (logBank NatLog.arg)) = 2 * m := by
    rw [harg, log_two_four_pow]
  obtain ⟨y, hy, hr, hm, -, -⟩ := NatLog.exec_rename logBank logBank_injective x
    (hfit.of_le (by omega)) (harg ▸ hfit.of_le (by omega)) (hlog ▸ hfit.of_le (by omega))
  refine ⟨y, ?_, hr.trans hlog, hm, fun i hi => hy.regs_eq (log_preserves i hi)⟩
  have he : 4 * Nat.log 2 (x.regs (logBank NatLog.arg)) + 5 = 8 * m + 5 := by omega
  simpa only [logarithm, he] using hy

/-- Read an actual six-word producer record at its computed ordinal. The input memory is
unchanged; arbitrary source words are loaded, rather than supplied as predecoded registers. -/
theorem exec_readRecord {W n D i out b : ℕ} (x : Data 320) (v : Fin 6 → ℕ)
    (hD : x.mem 1 = D) (hn : x.mem 3 = n)
    (hi : x.regs Reg.ordinal = i) (hout : x.regs 39 = out) (hb : x.regs 42 = b)
    (hrec : out + i * (6 + 2 * (n * D)) + 6 ≤ b)
    (hv : ∀ k : Fin 6, x.mem (out + i * (6 + 2 * (n * D)) + k.val) = v k)
    (hfit : Fits W (b + 2 * (n * D) + D + n + 128)) :
    ∃ y, ExecWithin W readRecord x y 28 ∧ y.mem = x.mem ∧
      y.regs Reg.dimension = D ∧ y.regs Reg.size = n ∧
      y.regs Reg.area = n * D ∧ y.regs Reg.twiceArea = 2 * (n * D) ∧
      y.regs Reg.base = b ∧ y.regs Reg.record = out + i * (6 + 2 * (n * D)) ∧
      y.regs Reg.rho = v 0 ∧ y.regs Reg.piece = v 1 ∧ y.regs Reg.queries = v 2 ∧
      y.regs Reg.count = v 3 ∧ y.regs Reg.left = v 4 ∧ y.regs Reg.right = v 5 ∧
      y.regs Reg.source = D ∧ y.regs Reg.one = 1 ∧ y.regs Reg.two = 2 ∧
      y.regs Reg.nineteen = 19 ∧ y.regs Reg.four = 4 := by
  let r := out + i * (n * D + n * D + 6)
  have hmul : n * D + n * D + 6 = 6 + 2 * (n * D) := by omega
  have hv' : ∀ k : Fin 6, x.mem (r + k.val) = v k := by simpa only [r, hmul] using hv
  have hrec' : r + 6 ≤ b := by simpa only [r, hmul] using hrec
  have hv0 : x.mem r = v 0 := hv' 0
  have hv1 : x.mem (r + 1) = v 1 := hv' 1
  have hv2 : x.mem (r + 1 + 1) = v 2 := hv' 2
  have hv3 : x.mem (r + 1 + 1 + 1) = v 3 := hv' 3
  have hv4 : x.mem (r + 1 + 1 + 1 + 1) = v 4 := hv' 4
  have hv5 : x.mem (r + 1 + 1 + 1 + 1 + 1) = v 5 := hv' 5
  dsimp only [r] at hrec' hv0 hv1 hv2 hv3 hv4 hv5
  refine WP.exists_execWithin ?_
  wram_exec [readRecord, hi, hout, hb, hD, hn, hv0, hv1, hv2, hv3, hv4, hv5]
  wram_simp [hmul]
  omega

private theorem writeHeader_preserves : ∀ i : Fin 320, i.val < 78 → writeHeader.Preserves i := by
  decide +kernel

/-- Fifteen actual arithmetic/copy/store instructions write the five original header words.
All metadata below register 78, including the complete producer bank, is preserved. -/
theorem exec_writeHeader {W b m n A Q : ℕ} (x : Data 320)
    (hb : x.regs Reg.base = b) (hm : x.regs Reg.destination = 2 * m)
    (hA : x.regs Reg.twiceArea = 2 * A) (hQ : x.regs Reg.count = Q)
    (hn : x.regs Reg.size = n) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (h19 : x.regs Reg.nineteen = 19) (h4 : x.regs Reg.four = 4)
    (hfit : Fits W (b + 19 * m + 2 * A + 2 * Q + 64)) :
    ∃ y, ExecWithin W writeHeader x y 15 ∧
      (Block.mk b 5).Realizes y.mem ![4 + 2 * A + 2 * Q, 19 * m, m, n, Q] ∧
      (∀ a, a < b ∨ b + 5 ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 320, i.val < 78 → y.regs i = x.regs i := by
  have hquot : 2 * m / 2 = m := by omega
  refine WP.exists_execWithin_preserves (fun i hi => writeHeader_preserves i hi) ?_
  wram_exec [writeHeader, hb, hm, hA, hQ, hn, h1, h2, h19, h4, hquot]
  intro hpres
  refine ⟨?_, fun a ha => by update_simp, hpres⟩
  intro j
  change Data.mem _ (b + j.val) = _
  (fin_cases j <;> (dsimp; update_simp)) <;> omega

theorem copyBank_injective : Function.Injective copyBank := fun _ _ h =>
  Fin.ext (by simpa only [copyBank, Nat.add_left_cancel_iff] using congrArg Fin.val h)

/-- The real copy loop preserves all adapter metadata and the complete producer register bank. -/
theorem exec_copy {W s d n : ℕ} (x : Data 320)
    (hs : x.regs Reg.source = s) (hd : x.regs Reg.destination = d)
    (hn : x.regs Reg.length = n) (hsep : s + n ≤ d)
    (hfit : Fits W (s + d + n + 2)) :
    ∃ y, ExecWithin W copy x y (7 * n + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d n ∧
      y.regs Reg.source = s ∧ y.regs Reg.destination = d ∧ y.regs Reg.length = n ∧
      ∀ i : Fin 320, i.val < 96 ∨ 103 ≤ i.val → y.regs i = x.regs i := by
  have hs' : (x.comap copyBank).regs ArrayCopy.src = s := hs
  have hd' : (x.comap copyBank).regs ArrayCopy.dst = d := hd
  have hn' : (x.comap copyBank).regs ArrayCopy.len = n := hn
  obtain ⟨y, hy, ⟨ym, ysrc, ydst, ylen⟩, hframe⟩ := ExecWithin.rename_post copyBank_injective
    (ArrayCopy.exec (w := W) (x.comap copyBank) (by fits) (by fits [hs', hn'])
      (by fits [hd', hn']) (by simpa only [hs', hd', hn'] using hsep))
  refine ⟨y, by simpa only [copy, hn'] using hy,
    by simpa only [Data.comap_mem, hs', hd', hn'] using ym,
    ysrc.trans hs', ydst.trans hd', ylen.trans hn', fun i hi => hframe i fun j hj => ?_⟩
  have h : 96 + j.val = i.val := congrArg Fin.val hj
  omega

/-- All three original arrays are copied with native loops, at fourteen instructions per
matrix cell/query pair plus constant argument and loop overhead. -/
theorem exec_copyInputs {W b A Q s t q : ℕ} (x : Data 320)
    (hb : x.regs Reg.base = b) (hA : x.regs Reg.area = A)
    (hQ : x.regs Reg.count = Q) (hs : x.regs Reg.left = s)
    (ht : x.regs Reg.right = t) (hq : x.regs Reg.queries = q)
    (hsb : s + A ≤ b) (htb : t + A ≤ b) (hqb : q + 2 * Q ≤ b)
    (hfit : Fits W (2 * b + 2 * A + 2 * Q + 64)) :
    ∃ y, ExecWithin W copyInputs x y (14 * A + 14 * Q + 21) ∧
      (∀ a < A, y.mem (b + 5 + a) = x.mem (s + a)) ∧
      (∀ a < A, y.mem (b + 5 + A + a) = x.mem (t + a)) ∧
      (∀ a < 2 * Q, y.mem (b + 5 + 2 * A + a) = x.mem (q + a)) ∧
      (∀ a, a < b + 5 ∨ b + 5 + 2 * A + 2 * Q ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 320, i.val < 96 → i ≠ Reg.address → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  unfold copyInputs deliverLeft deliverRight deliverQueries
  wram_exec [hs, hb, hA]
  wram_call (exec_copy (s := s) (d := b + 5) (n := A) _
    (by wram_simp) (by wram_simp) (by wram_simp)
    (by omega) (hfit.of_le (by omega))) with a ⟨am, asrc, adst, alen, ar⟩
  wram_simp at am
  have aA : a.regs Reg.area = A := (ar _ (Or.inl (by decide))).trans (by wram_simp [hA])
  have aRight : a.regs Reg.right = t := (ar _ (Or.inl (by decide))).trans (by wram_simp [ht])
  have aq : a.regs Reg.queries = q := (ar _ (Or.inl (by decide))).trans (by wram_simp [hq])
  have aQ : a.regs Reg.count = Q := (ar _ (Or.inl (by decide))).trans (by wram_simp [hQ])
  wram_exec [aRight, adst, aA]
  wram_call (exec_copy (s := t) (d := b + 5 + A) (n := A) _
    (by wram_simp) (by wram_simp)
    (by wram_simp [alen]) (by omega) (hfit.of_le (by omega))) with c ⟨cm, csrc, cdst, clen, cr⟩
  wram_simp at cm
  have cA : c.regs Reg.area = A := (cr _ (Or.inl (by decide))).trans (by wram_simp [aA])
  have cq : c.regs Reg.queries = q := (cr _ (Or.inl (by decide))).trans (by wram_simp [aq])
  have cQ : c.regs Reg.count = Q := (cr _ (Or.inl (by decide))).trans (by wram_simp [aQ])
  wram_exec [cq, cdst, cA, cQ]
  wram_call (exec_copy (s := q) (d := b + 5 + A + A) (n := Q + Q) _
    (by wram_simp) (by wram_simp) (by wram_simp)
    (by omega) (hfit.of_le (by omega))) with y ⟨ym, ysrc, ydst, ylen, yr⟩
  wram_simp at ym
  refine ⟨by wram_simp; omega, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun i hi hne => ?_⟩
  · rw [ym, ArrayCopy.copyPrefix_outside (by omega), cm,
      ArrayCopy.copyPrefix_outside (by omega), am, ArrayCopy.copyPrefix_read hj]
  · rw [ym, ArrayCopy.copyPrefix_outside (by omega), cm, ArrayCopy.copyPrefix_read hj,
      am, ArrayCopy.copyPrefix_outside (by omega)]
  · rw [show b + 5 + 2 * A + j = b + 5 + A + A + j by omega, ym, ArrayCopy.copyPrefix_read
      (by omega), cm, ArrayCopy.copyPrefix_outside (by omega), am,
      ArrayCopy.copyPrefix_outside (by omega)]
  · rw [ym, ArrayCopy.copyPrefix_outside (by omega), cm, ArrayCopy.copyPrefix_outside
      (by omega), am, ArrayCopy.copyPrefix_outside (by omega)]
  · obtain ⟨hsource, hdest, hlen⟩ : i ≠ Reg.source ∧ i ≠ Reg.destination ∧ i ≠ Reg.length := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hi (by decide)
    rw [yr i (Or.inl hi)]
    wram_simp [hsource, hdest, hlen, hne, cr i (Or.inl hi), ar i (Or.inl hi)]

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct
