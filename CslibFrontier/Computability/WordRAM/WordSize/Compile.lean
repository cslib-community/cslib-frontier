/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Multiword.Exact
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core bidirectional Word-RAM word-size compiler

This original module compiles structured Word-RAM programs
`Cslib.WordRAM.Code (wordBasis isExact) r` over either `Basis.exact` (`isExact = true`) or
`Basis.standard` (`isExact = false`) into `Cslib.WordRAM.Code .exact` programs running at a runtime
target word width `w₂` while storing `S` active `w₁`-bit logical words tightly in
`[base, base + packedWords S w₁ w₂)` (zero slack words beyond `⌈S * w₁ / w₂⌉`, reusing
`CslibFrontier.Computability.WordRAM.WordSize.BitStream`). Target programs transport to
`Basis.standard` via `ExecBounded.mapSimulates Basis.Simulates.exactStandard`.

Two paths share one simulation interface:

* **Growing fast path (`w₁ ≤ w₂`, `0 < w₂`):** `SingleRel`, `compileOpSingle`, and
  `compileCodeSingleWithRand` store each logical register in one physical register plus `base`,
  `w₁`, and `10` scratch registers, dilating instruction count by at most `singleStepFactor = 57`
  with no literal-size overhead.
* **Shrinking / general path (`w₁ ≤ C * w₂`, `2 ≤ w₂`, `Fits w₂ w₁`):** `MultiRel`,
  `compileOpMulti`, and `compileCodeMultiWithRand` store each logical register in `3 * C`
  little-endian half-word digits of radix `Multiword.radix w₂ = 2 ^ (w₂ / 2)` (justified by
  `width_le_three_mul_half`), reusing the runtime-width exact-basis arithmetic routines in
  `CslibFrontier.Computability.WordRAM.Multiword.Exact`. Because target code is uniform in `w₂`,
  compile-time literals `v ≥ 4` are synthesized in base `2` while `v < 4` use a direct `.const`.
  With `d = 3 * C`, the per-step bound `multiStepFactor C (maxConstBits c)` includes the literal
  term `(4 * (3 * C) + 1) * maxConstBits c = (12 * C + 1) * maxConstBits c`, where
  `maxConstBits c` takes the maximum of `Nat.log 2 v + 1` (nonzero even when `v < 4`) across all
  `.const _ v` nodes in the structured program `c` (`0` if `c` has none).
* **Runtime-dispatched bidirectional entry:** `compileCodeWithRand` and `compileCode` inspect `w₂`
  via `Op.exactWidth` and route `w₁ ≤ w₂` through the single-register fast path (converting the `r`
  register files once at entry and exit) and `w₂ < w₁` through the multi-limb path.

Dispatch, bit-stream memory access, limb conversion, and width-dependent multi-limb arithmetic
routines (addition, subtraction, nonzero multiplication, nonzero-divisor division/modulo, and
shifts) invoke `Op.exactWidth` so target code is uniform in `w₂`. Width-independent subroutines
(`bitwiseCode`, `copyBank`, `mulCode 0 0`, and the zero-divisor guard `isZeroCode` taken on
`Basis.standard` division/modulo by zero) do not execute `Op.exactWidth`, and this module does not
state a `Code.ReadsWidth` theorem. The `WithRand` entry points take caller-supplied translation
hooks for `Code.rand` and export non-exposed constructor/unfolding equations
(`compileCodeSingleWithRand_*`, `compileCodeMultiWithRand_*`, `compileCodeWithRand_def`) for
randomized word-size compilers; the `*_execBounded` theorems below cover deterministic
`ExecBoundedExact` runs that never step through `Code.rand`.

## Main definitions

* `Cslib.WordRAM.WordSize.wordBasis`: selects `Basis.exact` (`true`) or `Basis.standard` (`false`).
* `Cslib.WordRAM.WordSize.maxConstBits`: maximum base-2 bit length (`Nat.log 2 v + 1`) of constant
  literals appearing in a structured program (`0` if none).
* `Cslib.WordRAM.WordSize.loadWordConstCode`: base-2 synthesis of a single-word literal using direct
  `.const` for `c < 4`.
* `Cslib.WordRAM.WordSize.splitWordCode`, `Cslib.WordRAM.WordSize.assembleLimbsCode`: register-only
  half-word limb conversion and word-bounded saturating assembly helpers (with layout indices
  `splitWordIn`, `splitWordOut`, `assembleOut`, `assembleSat`, `assembleIn`).
* `Cslib.WordRAM.WordSize.singleRegs`, `Cslib.WordRAM.WordSize.singleStepFactor`,
  `Cslib.WordRAM.WordSize.SingleRel`, `Cslib.WordRAM.WordSize.compileOpSingle`,
  `Cslib.WordRAM.WordSize.compileCodeSingleWithRand` (with `@[simp]` constructor equations
  `compileCodeSingleWithRand_{skip,op,rand,seq,branch,loop,loopUntil}`),
  `Cslib.WordRAM.WordSize.compileCodeSingle`: single-register growing compiler.
* `Cslib.WordRAM.WordSize.multiScratchCount`, `Cslib.WordRAM.WordSize.multiRegs`,
  `Cslib.WordRAM.WordSize.scratchEmbed`, `Cslib.WordRAM.WordSize.scratchSlice`,
  `Cslib.WordRAM.WordSize.copyToScratch`, `Cslib.WordRAM.WordSize.copyFromScratch`,
  `Cslib.WordRAM.WordSize.multiStepFactor`, `Cslib.WordRAM.WordSize.MultiRel`,
  `Cslib.WordRAM.WordSize.compileCondMulti`, `Cslib.WordRAM.WordSize.compileOpMulti`,
  `Cslib.WordRAM.WordSize.compileCodeMultiWithRand` (with `@[simp]` constructor equations
  `compileCodeMultiWithRand_{skip,op,rand,seq,branch,loop,loopUntil}`),
  `Cslib.WordRAM.WordSize.compileCodeMulti`: multi-limb compiler for `d = 3 * C` digits per logical
  register and its shared limb-copy scratch helpers.
* `Cslib.WordRAM.WordSize.bidirRegs`, `Cslib.WordRAM.WordSize.bidirSingleMap`,
  `Cslib.WordRAM.WordSize.unpackAllRegsCode`, `Cslib.WordRAM.WordSize.packAllRegsCode`,
  `Cslib.WordRAM.WordSize.compileCodeWithRand` (with unfolding equation `compileCodeWithRand_def`),
  `Cslib.WordRAM.WordSize.compileCode`: runtime-dispatched bidirectional compiler.

## Main results

* `two_pow_le_radix_pow`, `le_packedWords_of_le`: radix-capacity and non-growing packed-word bounds.
* `loadWordConstCode_isRegOnlyCode`, `loadWordConstCode_exec`: constant synthesis in a single word.
* `splitWordCode_isRegOnlyCode`, `splitWordCode_exec`, `assembleLimbsCode_isRegOnlyCode`,
  `assembleLimbsCode_exec`: limb conversion specifications.
* `copyToScratch_size`, `copyToScratch_isRegOnlyCode`, `copyToScratch_exec`,
  `copyFromScratch_isRegOnlyCode`, `copyFromScratch_exec`: shared multi-limb scratch-bank copy
  specifications.
* `singleRel_set`, `compileOpSingle_execBounded`, `compileCodeSingleWithRand_execBounded`,
  `compileCodeSingle_execBounded`: frontier-bounded simulation for `w₁ ≤ w₂`.
* `multiRel_frame_ge`, `compileCondMulti_execBounded`, `compileOpMulti_execBounded`,
  `compileCodeMultiWithRand_execBounded`, `compileCodeMulti_execBounded`: frontier-bounded
  simulation for `w₁ ≤ C * w₂` and `2 ≤ w₂` (`1 ≤ w₂` for `compileCondMulti_execBounded`).
* `unpackAllRegsCode_isRegOnlyCode`, `unpackAllRegsCode_exec`, `packAllRegsCode_isRegOnlyCode`,
  `packAllRegsCode_exec`, `compileCodeWithRand_execBounded`, `compileCode_execBounded`:
  frontier-bounded bidirectional simulation dispatching at runtime on `w₁ ≤ w₂`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr one_lt_radix radix_sq_le
  radix_fits)
open Cslib.WordRAM.Multiword.Workspace (total carry base zero IsDigit digit_ne)
open Cslib.WordRAM.Multiword.Schoolbook (registers registers_bounds leftRegs rightRegs outputRegs
  lowRegs)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 1: Shared basis parameter and arithmetic helpers -/

/-- Select the exact (`true`) or standard (`false`) Word-RAM operation basis so both share one
compiler and simulation proof. -/
@[expose] def wordBasis (isExact : Bool) : Basis :=
  match isExact with
  | true => .exact
  | false => .standard

private def evalWordBin (isExact : Bool) (f : BinOp) (a b : ℕ) : Option ℕ :=
  if isExact then f.evalExact a b else some (f.eval a b)

/-- Maximum `Nat.log 2 c + 1` across all `Op.const` literals in a structured program (`0` if the
program contains no constant instructions). -/
@[expose] def maxConstBits {B : Basis} {r : ℕ} : Code B r → ℕ
  | .op (.const _ v) => Nat.log 2 v + 1
  | .seq c₁ c₂ | .branch _ c₁ c₂ => max (maxConstBits c₁) (maxConstBits c₂)
  | .loop _ body | .loopUntil _ body => maxConstBits body
  | .skip | .op _ | .rand _ _ => 0

private theorem log2_div_two_add_one {c : ℕ} (hc : 4 ≤ c) :
    Nat.log 2 (c / 2) + 1 = Nat.log 2 c := by
  conv_rhs => rw [Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega)]

/-- Any `d` little-endian `Multiword.radix w₂` digits span at least `2 ^ w₁` values once
`w₁ ≤ d * (w₂ / 2)`. -/
theorem two_pow_le_radix_pow {d w₁ w₂ : ℕ} (hcap : w₁ ≤ d * (w₂ / 2)) :
    2 ^ w₁ ≤ radix w₂ ^ d := by
  rw [radix, ← pow_mul, Nat.mul_comm]
  exact Nat.pow_le_pow_right Nat.two_pos hcap

/-- Packing `S` words at least as wide as the target word width `w₂ > 0` requires at least `S`
physical words. -/
theorem le_packedWords_of_le {S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hle : w₂ ≤ w₁) :
    S ≤ packedWords S w₁ w₂ := by
  have h1 : S * w₂ ≤ S * w₁ := Nat.mul_le_mul_left S hle
  have h2 : S * w₁ ≤ w₂ * packedWords S w₁ w₂ := mul_le_mul_packedWords hw₂
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hw₂

private theorem fits_idx_of_packed {base S w₁ w₂ idx : ℕ} (hw₂ : 0 < w₂)
    (hidx_lt : Fits w₁ idx) (hidx : idx < S) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) :
    Fits w₂ idx := by
  rcases le_or_gt w₁ w₂ with hle | hgt
  · exact hidx_lt.mono hle
  · exact lt_of_lt_of_le hidx ((le_packedWords_of_le hw₂ hgt.le).trans (by omega))

private theorem value_reverse_aux {r : ℕ} (β : ℕ) (x : Data r) (ds : List (Fin r)) (acc : ℕ) :
    ds.reverse.foldl (fun a i => a * β + x.regs i) acc =
      acc * β ^ ds.length + value β x ds := by
  induction ds generalizing acc with
  | nil => simp [value]
  | cons d ds ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      value_cons, List.length_cons, pow_succ, ih]
    ring

/-- Transport limb digit-boundedness across register lists holding identical values. -/
theorem bounded_of_map_eq {r₁ r₂ β : ℕ} {x₁ : Data r₁} {x₂ : Data r₂}
    {ds₁ : List (Fin r₁)} {ds₂ : List (Fin r₂)} (hmap : ds₂.map x₂.regs = ds₁.map x₁.regs)
    (hbd : Bounded β x₁ ds₁) : Bounded β x₂ ds₂ := fun _ ha => by
  have hm := hmap ▸ List.mem_map_of_mem (f := x₂.regs) ha
  obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm
  exact hbe ▸ hbd b hb

private theorem value_of_map_eq {r₁ r₂ β : ℕ} {x₁ : Data r₁} {x₂ : Data r₂}
    {ds₁ : List (Fin r₁)} {ds₂ : List (Fin r₂)} (hmap : ds₂.map x₂.regs = ds₁.map x₁.regs) :
    value β x₂ ds₂ = value β x₁ ds₁ :=
  congrArg (Nat.ofDigits β) hmap

private theorem eq_zero_of_add_mul_lt {a c b : ℕ} (heq : a + c * b < b) : c = 0 := by
  by_contra hne
  have := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hne)
  omega

private theorem copyBank_size {B : Basis} {r k : ℕ} (src dst : Fin k → Fin r) (idle : Fin r) :
    (copyBank (B := B) src dst idle).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ n ih => simp [copyBank, ih, Nat.add_comm]

private theorem exactBinWithin {r w : ℕ} {f : BinOp} {d i j : Fin r} {x : Data r} {v : ℕ}
    (hf : f.evalExact (x.regs i) (x.regs j) = some v) (hv : Fits w v) :
    ExecWithin (B := .exact) w (.op (.exactBin f d i j)) x (x.set d v) 1 :=
  ExecWithin.op (by
    simp only [Op.eval_exactBin, hf, Option.bind_some]
    exact Data.put_of_fits hv)

private theorem exactBinBounded {r w L : ℕ} {f : BinOp} {d i j : Fin r} {x : Data r} {v : ℕ}
    (hf : f.evalExact (x.regs i) (x.regs j) = some v) (hv : Fits w v) :
    ExecBounded (B := .exact) w L (.op (.exactBin f d i j)) x (x.set d v) 1 :=
  ExecBounded.op trivial
    (by simp only [Op.eval_exactBin, hf, Option.bind_some]; exact Data.put_of_fits hv)

private theorem copyEq {r w L : ℕ} {d s : Fin r} {x : Data r} {v : ℕ} (h : x.regs s = v) :
    ExecBounded (B := .exact) w L (.op (.copy d s)) x (x.set d v) 1 :=
  h ▸ ExecBounded.copy

private theorem two_pow_pred_add_pred {w : ℕ} (hw : 1 ≤ w) :
    2 ^ (w - 1) + (2 ^ (w - 1) - 1) = 2 ^ w - 1 := by
  have h : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hw]
  have hp : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  omega

/-! ## Section 2: Single-word and multi-limb register conversion helpers -/

/-- Synthesize literal `c` in register `dst` using scratch register `tmp`: emits a single direct
`.const` for `c < 4` and builds larger literals MSB-first in base `2`. -/
def loadWordConstCode {r : ℕ} (dst tmp : Fin r) (c : ℕ) : Code .exact r :=
  if _ : c < 4 then
    .op (.const dst c)
  else
    .seq (loadWordConstCode dst tmp (c / 2))
      (.seq (.op (.exactBin .add dst dst dst))
        (if c % 2 = 1 then
          .seq (.op (.const tmp 1)) (.op (.exactBin .add dst dst tmp))
        else .skip))
termination_by c

/-- `loadWordConstCode` uses only register instructions. -/
theorem loadWordConstCode_isRegOnlyCode {r : ℕ} (dst tmp : Fin r) (c : ℕ) :
    IsRegOnlyCode (loadWordConstCode dst tmp c) := by
  unfold loadWordConstCode
  split_ifs
  · trivial
  · exact ⟨loadWordConstCode_isRegOnlyCode dst tmp (c / 2), trivial, trivial, trivial⟩
  · exact ⟨loadWordConstCode_isRegOnlyCode dst tmp (c / 2), trivial, trivial⟩
termination_by c

/-- `loadWordConstCode dst tmp c` loads any word-fitting literal `c` (`Fits w c`) in at most
`3 * (Nat.log 2 c + 1)` exact-basis instructions, preserving `mem` and all registers other than
`dst` and `tmp`. -/
theorem loadWordConstCode_exec {r w : ℕ} {dst tmp : Fin r} (hne : dst ≠ tmp) (c : ℕ)
    (hc : Fits w c) (x : Data r) :
    ∃ y, ExecWithin w (loadWordConstCode dst tmp c) x y (3 * (Nat.log 2 c + 1)) ∧
      y.regs dst = c ∧ y.mem = x.mem ∧ ∀ i, i ≠ dst → i ≠ tmp → y.regs i = x.regs i := by
  unfold loadWordConstCode
  by_cases h4 : c < 4
  · rw [dite_eq_left h4]
    exact ⟨x.set dst c, (ExecWithin.const hc).mono (by omega), by simp, rfl,
      fun i hd _ => by simp [hd]⟩
  · rw [dite_eq_right h4]
    have hlog := log2_div_two_add_one (by omega : 4 ≤ c)
    obtain ⟨z, hz, hzd, hzm, hzf⟩ := loadWordConstCode_exec hne (c / 2)
      (hc.of_le (Nat.div_le_self _ _)) x
    have hdbl : ExecWithin (B := .exact) w (.op (.exactBin .add dst dst dst)) z
        (z.set dst (c / 2 + c / 2)) 1 :=
      exactBinWithin (by simp [hzd]) (by fits)
    have h1f : Fits w 1 := by fits
    split_ifs with hodd
    · let u := (z.set dst (c / 2 + c / 2)).set tmp 1
      have hset1 : ExecWithin (B := .exact) w (.op (.const tmp 1))
          (z.set dst (c / 2 + c / 2)) u 1 :=
        ExecWithin.const h1f
      have hadd1 : ExecWithin (B := .exact) w (.op (.exactBin .add dst dst tmp)) u
          (u.set dst c) 1 :=
        exactBinWithin (by simp [u, hne]; omega) hc
      refine ⟨u.set dst c, (hz.seq (hdbl.seq (hset1.seq hadd1))).mono (by omega),
        by simp, hzm, fun i hd ht => ?_⟩
      simp [u, hd, ht, hzf i hd ht]
    · have heq : c / 2 + c / 2 = c := by omega
      exact ⟨z.set dst c,
        (hz.seq ((heq ▸ hdbl).seq (Cslib.Program.ExecWithin.skip (T := 0)))).mono (by omega),
        by simp, hzm, fun i hd ht => by simp [hd, hzf i hd ht]⟩
termination_by c

private def radixSetupCode {r : ℕ} : Code .exact (r + 4) :=
  .seq (.op (.exactWidth total)) <|
  .seq (.op (.const carry 2)) <|
  .seq (.op (.exactBin .div zero total carry)) <|
  .seq (.op (.const carry 1)) <|
  .op (.exactBin .shiftLeft base carry zero)

private theorem radixSetupCode_isRegOnlyCode {r : ℕ} : IsRegOnlyCode (radixSetupCode (r := r)) := by
  simp [radixSetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactWidth, Op.exactBin]

private theorem radixSetupCode_exec {r w : ℕ} (hw : 2 ≤ w) (x : Data (r + 4)) :
    ∃ y, ExecWithin w radixSetupCode x y 5 ∧
      y.regs base = radix w ∧ y.regs carry = 1 ∧ y.mem = x.mem ∧
      ∀ i, IsDigit i → y.regs i = x.regs i := by
  have hsh : 1 <<< (w / 2) = radix w := by
    rw [Nat.shiftLeft_eq, one_mul]
    rfl
  have h2 : Fits w 2 := by fits
  have h1 : Fits w 1 := by fits
  have hh : Fits w (w / 2) := by fits [fits_self w]
  wram_exec [radixSetupCode, fits_self w, h2, h1, hh, radix_fits hw, hsh]
  refine ⟨by wram_simp, by wram_simp, rfl, fun i hi => ?_⟩
  obtain ⟨ht, hc, hb, hz⟩ := digit_ne hi
  wram_simp

/-- Input word register for `splitWordCode`. -/
abbrev splitWordIn (d : ℕ) : Fin (d + 5) := ⟨4, by omega⟩

/-- Output little-endian `Multiword.radix w₂` limb registers for `splitWordCode`. -/
abbrev splitWordOut (d : ℕ) : List (Fin (d + 5)) :=
  registers (r := d + 1) 1 d (by omega)

private def splitWordLoop {r : ℕ} : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | a :: as =>
    .seq (.op (.exactBin .mod a zero base))
      (.seq (.op (.exactBin .div zero zero base)) (splitWordLoop as))

private theorem splitWordLoop_isRegOnlyCode {r : ℕ} (ds : List (Fin (r + 4))) :
    IsRegOnlyCode (splitWordLoop ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, trivial, ih⟩

private theorem splitWordLoop_exec {r w : ℕ} (ds : List (Fin (r + 4)))
    (hdig : ∀ i ∈ ds, IsDigit i) (hnd : ds.Nodup) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hzfit : Fits w (x.regs zero)) :
    ∃ y, ExecWithin w (splitWordLoop ds) x y (2 * ds.length) ∧
      Bounded (radix w) y ds ∧ value (radix w) y ds = x.regs zero % radix w ^ ds.length ∧
      y.regs base = radix w ∧ y.mem = x.mem ∧ ∀ i, i ≠ zero → i ∉ ds → y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil =>
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp [Bounded], by simp [value, Nat.mod_one],
      hbase, rfl, fun _ _ _ => rfl⟩
  | cons d ds ih =>
    have hβ : 0 < radix w := Nat.two_pow_pos _
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨_, _, hdb, hdz⟩ := digit_ne (hdig d List.mem_cons_self)
    let x₀ := x.set d (x.regs zero % radix w)
    let x₁ := x₀.set zero (x.regs zero / radix w)
    have hs1 : ExecWithin (B := .exact) w (.op (.exactBin .mod d zero base)) x x₀ 1 :=
      exactBinWithin (by simp [hbase, hβ.ne']) (by fits)
    have hs2 : ExecWithin (B := .exact) w (.op (.exactBin .div zero zero base)) x₀ x₁ 1 :=
      exactBinWithin (by simp [x₀, hbase, hβ.ne', hdb.symm, hdz.symm]) (by fits)
    obtain ⟨y, hy, hyb, hyval, hybase, hym, hyf⟩ := ih
      (fun i hi => hdig i (List.mem_cons_of_mem d hi)) hnd' x₁
      (by simp [x₁, x₀, hdb.symm, hbase])
      (by simp only [x₁, Data.set_regs, Function.update_self]; fits)
    refine ⟨y, (hs1.seq (hs2.seq hy)).mono (by simp only [List.length_cons]; omega),
      fun i hi => ?_, ?_, hybase, hym, fun i hiz hid => ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · rw [hyf i hdz hdnot]
        simp [x₁, x₀, hdz, Nat.mod_lt _ hβ]
      · exact hyb i hi
    · rw [value_cons, hyf d hdz hdnot, hyval]
      simp only [x₁, x₀, Data.set_regs, Function.update_of_ne hdz, Function.update_self,
        List.length_cons, pow_succ', Nat.mod_mul]
    · rw [hyf i hiz (List.not_mem_of_not_mem_cons hid)]
      simp [x₁, x₀, hiz, List.ne_of_not_mem_cons hid]

/-- Split a single physical `w₂`-bit word in `splitWordIn d` into `d` little-endian
`Multiword.radix w₂` digits in `splitWordOut d`. -/
def splitWordCode (d : ℕ) : Code .exact (d + 5) :=
  .seq radixSetupCode (.seq (.op (.copy zero (splitWordIn d))) (splitWordLoop (splitWordOut d)))

/-- `splitWordCode` performs no memory accesses or random sampling. -/
theorem splitWordCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (splitWordCode d) :=
  ⟨radixSetupCode_isRegOnlyCode, trivial, splitWordLoop_isRegOnlyCode _⟩

/-- `splitWordCode d` decomposes `x.regs (splitWordIn d)` modulo `radix w₂ ^ d` in `2 * d + 6`
instructions for `2 ≤ w₂`, preserving `mem` and `splitWordIn d`. -/
theorem splitWordCode_exec {w₂ : ℕ} (hw₂ : 2 ≤ w₂) (d : ℕ) (x : Data (d + 5))
    (hfit : Fits w₂ (x.regs (splitWordIn d))) :
    ∃ y, ExecWithin w₂ (splitWordCode d) x y (2 * d + 6) ∧
      Bounded (radix w₂) y (splitWordOut d) ∧
      value (radix w₂) y (splitWordOut d) = x.regs (splitWordIn d) % radix w₂ ^ d ∧
      y.mem = x.mem ∧ y.regs (splitWordIn d) = x.regs (splitWordIn d) := by
  obtain ⟨u, hu, hub, _, hum, huf⟩ := radixSetupCode_exec hw₂ x
  have huin : u.regs (splitWordIn d) = x.regs (splitWordIn d) :=
    huf _ (by simp [IsDigit])
  obtain ⟨y, hy, hyb, hyval, _, hym, hyf⟩ := splitWordLoop_exec (w := w₂) (splitWordOut d)
    (fun _ hi => by have := registers_bounds hi; simp [IsDigit]; omega)
    (Multiword.Schoolbook.nodup_registers 1 d _) (u.set zero (u.regs (splitWordIn d)))
    (by simp [hub]) (by simp [huin, hfit])
  have hnot : splitWordIn d ∉ splitWordOut d := fun hm => by
    have := registers_bounds hm; dsimp at this; omega
  refine ⟨y, (hu.seq (ExecWithin.copy.seq hy)).mono (by simp [splitWordOut, registers]; omega),
    hyb, by simpa [huin, splitWordOut, registers] using hyval, hym.trans hum, ?_⟩
  rw [hyf _ (by simp [splitWordIn, zero]) hnot]
  simpa using huin

private def doubleAddBitLoop {r : ℕ} : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | a :: as =>
    .seq (.op (.exactBin .add total a a)) <|
    .seq (.op (.exactBin .add total total carry)) <|
    .seq (.op (.exactBin .mod a total base)) <|
    .seq (.op (.exactBin .div carry total base)) <|
    doubleAddBitLoop as

private theorem doubleAddBitLoop_isRegOnlyCode {r : ℕ} (ds : List (Fin (r + 4))) :
    IsRegOnlyCode (doubleAddBitLoop ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, trivial, trivial, trivial, ih⟩

private theorem doubleAddBitLoop_exec {r w : ℕ} (hw : 2 ≤ w) (ds : List (Fin (r + 4)))
    (hdig : ∀ i ∈ ds, IsDigit i) (hnd : ds.Nodup) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hbd : Bounded (radix w) x ds) (hc : x.regs carry ≤ 1) :
    ∃ y, ExecWithin w (doubleAddBitLoop ds) x y (4 * ds.length) ∧
      Bounded (radix w) y ds ∧
      value (radix w) y ds + y.regs carry * radix w ^ ds.length =
        2 * value (radix w) x ds + x.regs carry ∧
      y.regs base = radix w ∧ y.mem = x.mem ∧
      ∀ i, i ≠ total → i ≠ carry → i ∉ ds → y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil =>
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp [Bounded], by simp [value], hbase, rfl,
      fun _ _ _ _ => rfl⟩
  | cons d ds ih =>
    have hβ : 2 ≤ radix w := one_lt_radix hw
    have hsq : radix w ^ 2 ≤ 2 ^ w := radix_sq_le w
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hdt, hdc, hdb, _⟩ := digit_ne (hdig d List.mem_cons_self)
    have ha : x.regs d < radix w := hbd d List.mem_cons_self
    set t := x.regs d + x.regs d + x.regs carry
    have htfit : Fits w t := lt_of_lt_of_le (by dsimp only [t]; nlinarith) hsq
    let x₄ := (((x.set total (x.regs d + x.regs d)).set total t).set d (t % radix w)).set carry
      (t / radix w)
    have hx₄f : ∀ i, i ≠ total → i ≠ carry → i ≠ d → x₄.regs i = x.regs i := fun i ht hc' hd => by
      dsimp only [x₄, Data.set_regs]
      update_simp
    have hx₁ds : ∀ i ∈ ds, x₄.regs i = x.regs i := fun i hi => by
      obtain ⟨hit, hic, _, _⟩ := digit_ne (hdig i (List.mem_cons_of_mem d hi))
      exact hx₄f i hit hic (fun h => hdnot (h ▸ hi))
    have hqle : t / radix w ≤ 1 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp only [t]; omega))
    obtain ⟨y, hy, hyb, hyeq, hybase, hym, hyf⟩ := ih
      (fun i hi => hdig i (List.mem_cons_of_mem d hi)) hnd' x₄
      (by have hdb' : base ≠ d := hdb.symm; wram_simp [x₄, hbase])
      (fun i hi => hx₁ds i hi ▸ hbd i (List.mem_cons_of_mem d hi)) (by simp [x₄, hqle])
    rw [value_congr hx₁ds] at hyeq
    have hyd : y.regs d = t % radix w := by
      rw [hyf d hdt hdc hdnot]
      wram_simp [x₄]
    have h4 : ExecWithin (B := .exact) w (doubleAddBitLoop (d :: ds)) x y
        (1 + (1 + (1 + (1 + 4 * ds.length)))) :=
      (exactBinWithin rfl (by fits)).seq <|
      (exactBinWithin (by simp [total, carry, t]) htfit).seq <|
      (exactBinWithin (by simp [Fin.ext_iff, total, base, hbase, show radix w ≠ 0 by omega])
        (by fits)).seq <|
      (exactBinWithin (by
        have hdt' : total ≠ d := hdt.symm
        have hdb' : base ≠ d := hdb.symm
        wram_simp [hbase, show radix w ≠ 0 by omega]) (by fits)).seq hy
    refine ⟨y, h4.mono (by simp only [List.length_cons]; omega),
      fun i hi => (List.mem_cons.mp hi).elim (fun h => h ▸ hyd ▸ Nat.mod_lt t (by omega)) (hyb i),
      ?_, hybase, hym, fun i hit hic hid => (hyf i hit hic (List.not_mem_of_not_mem_cons hid)).trans
        (hx₄f i hit hic (List.ne_of_not_mem_cons hid))⟩
    have hmd : t % radix w + radix w * (t / radix w) = t := Nat.mod_add_div t (radix w)
    rw [show x₄.regs carry = t / radix w from by simp [x₄]] at hyeq
    rw [value_cons, value_cons, hyd, List.length_cons, pow_succ]
    calc t % radix w + radix w * value (radix w) y ds +
          y.regs carry * (radix w ^ ds.length * radix w)
        = t % radix w + radix w * (value (radix w) y ds +
          y.regs carry * radix w ^ ds.length) := by ring
      _ = (t % radix w + radix w * (t / radix w)) + 2 * radix w * value (radix w) x ds := by
          rw [hyeq]
          ring
      _ = 2 * (x.regs d + radix w * value (radix w) x ds) + x.regs carry := by
          rw [hmd]
          dsimp only [t]
          ring

private def loadConstBits (d c : ℕ) : Code .exact (d + 5) :=
  if _ : c < 4 then
    .seq (.op (.const zero c)) (splitWordLoop (splitWordOut d))
  else
    .seq (loadConstBits d (c / 2))
      (.seq (.op (.const carry (c % 2))) (doubleAddBitLoop (splitWordOut d)))
termination_by c

private theorem loadConstBits_isRegOnlyCode (d c : ℕ) : IsRegOnlyCode (loadConstBits d c) := by
  unfold loadConstBits
  split_ifs
  · exact ⟨trivial, splitWordLoop_isRegOnlyCode _⟩
  · exact ⟨loadConstBits_isRegOnlyCode d (c / 2), trivial, doubleAddBitLoop_isRegOnlyCode _⟩
termination_by c

private theorem loadConstBits_exec {w₂ : ℕ} (hw₂ : 2 ≤ w₂) (d c : ℕ) (hc : c < radix w₂ ^ d)
    (x : Data (d + 5)) (hbase : x.regs base = radix w₂) :
    ∃ y, ExecWithin w₂ (loadConstBits d c) x y ((4 * d + 1) * (Nat.log 2 c + 1) + 2 * d + 1) ∧
      Bounded (radix w₂) y (splitWordOut d) ∧ value (radix w₂) y (splitWordOut d) = c ∧
      y.regs base = radix w₂ ∧ y.mem = x.mem := by
  have hdig : ∀ i ∈ splitWordOut d, IsDigit i := fun _ hi => by
    have := registers_bounds hi
    simp [IsDigit]
    omega
  have hnd := Multiword.Schoolbook.nodup_registers (r := d + 1) 1 d (by omega)
  unfold loadConstBits
  by_cases h4 : c < 4
  · rw [dite_eq_left h4]
    have hcf : Fits w₂ c :=
      lt_of_lt_of_le h4 (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂))
    obtain ⟨y, hy, hyb, hyval, hybase, hym, _⟩ :=
      splitWordLoop_exec (w := w₂) (splitWordOut d) hdig hnd (x.set zero c) (by simp [hbase])
        (by simp [hcf])
    exact ⟨y, ((ExecWithin.const hcf).seq hy).mono (by simp [splitWordOut, registers]; omega),
      hyb, by simpa [splitWordOut, registers, Nat.mod_eq_of_lt hc] using hyval, hybase, hym⟩
  · rw [dite_eq_right h4]
    have hlog := log2_div_two_add_one (by omega : 4 ≤ c)
    obtain ⟨z, hz, hzb, hzval, hzbase, hzm⟩ :=
      loadConstBits_exec hw₂ d (c / 2) (lt_of_le_of_lt (Nat.div_le_self _ _) hc) x hbase
    have hbf : Fits w₂ (c % 2) := by fits
    have hzeq : ∀ i ∈ splitWordOut d, (z.set carry (c % 2)).regs i = z.regs i := fun i hi =>
      Function.update_of_ne (digit_ne (hdig i hi)).2.1 _ _
    obtain ⟨y, hy, hyb, hyeq, hybase, hym, _⟩ := doubleAddBitLoop_exec hw₂ (splitWordOut d) hdig hnd
      (z.set carry (c % 2)) (by simp [hzbase]) (fun i hi => hzeq i hi ▸ hzb i hi) (by simp; omega)
    have hlen_out : (splitWordOut d).length = d := List.length_ofFn
    rw [value_congr hzeq, hzval, show (z.set carry (c % 2)).regs carry = c % 2 from by simp,
      hlen_out, Nat.div_add_mod c 2] at hyeq
    have hcarry0 : y.regs carry = 0 := eq_zero_of_add_mul_lt (hyeq.symm ▸ hc)
    exact ⟨y, (hz.seq ((ExecWithin.const hbf).seq hy)).mono (by rw [hlen_out, ← hlog]; nlinarith),
      hyb, by rw [hcarry0, zero_mul, add_zero] at hyeq; exact hyeq, hybase, hym.trans hzm⟩
termination_by c

private def loadConstCode (d c : ℕ) : Code .exact (d + 5) :=
  if c < 4 then
    .seq (.op (.const (splitWordIn d) c)) (splitWordCode d)
  else
    .seq radixSetupCode (loadConstBits d c)

private theorem loadConstCode_isRegOnlyCode (d c : ℕ) : IsRegOnlyCode (loadConstCode d c) := by
  unfold loadConstCode
  split_ifs
  · exact ⟨trivial, splitWordCode_isRegOnlyCode d⟩
  · exact ⟨radixSetupCode_isRegOnlyCode, loadConstBits_isRegOnlyCode d c⟩

private theorem loadConstCode_exec {w₂ : ℕ} (hw₂ : 2 ≤ w₂) (d c : ℕ) (hc : c < radix w₂ ^ d)
    (x : Data (d + 5)) :
    ∃ y, ExecWithin w₂ (loadConstCode d c) x y ((4 * d + 1) * (Nat.log 2 c + 1) + 2 * d + 7) ∧
      Bounded (radix w₂) y (splitWordOut d) ∧ value (radix w₂) y (splitWordOut d) = c ∧
      y.mem = x.mem := by
  unfold loadConstCode
  split_ifs with h4
  · have hcf : Fits w₂ c :=
      lt_of_lt_of_le h4 (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂))
    obtain ⟨y, hy, hyb, hyval, hym, _⟩ :=
      splitWordCode_exec hw₂ d (x.set (splitWordIn d) c) (by simp [hcf])
    exact ⟨y, ((ExecWithin.const hcf).seq hy).mono (by omega), hyb,
      by simpa [Nat.mod_eq_of_lt hc] using hyval, hym⟩
  · obtain ⟨u, hu, hub, _, hum, _⟩ := radixSetupCode_exec hw₂ x
    obtain ⟨y, hy, hyb, hyval, _, hym⟩ := loadConstBits_exec hw₂ d c hc u hub
    exact ⟨y, (hu.seq hy).mono (by omega), hyb, hyval, hym.trans hum⟩

private abbrev assembleLim (d : ℕ) : Fin (d + 9) := ⟨4, by omega⟩

/-- Output register for `assembleLimbsCode`. -/
abbrev assembleOut (d : ℕ) : Fin (d + 9) := ⟨5, by omega⟩

/-- Overflow/saturation flag (`0` iff value fits in `w₂` bits, `1` otherwise) for
`assembleLimbsCode`. -/
abbrev assembleSat (d : ℕ) : Fin (d + 9) := ⟨6, by omega⟩

private abbrev assembleQuot (d : ℕ) : Fin (d + 9) := ⟨7, by omega⟩
private abbrev assembleRem (d : ℕ) : Fin (d + 9) := ⟨8, by omega⟩

/-- Input little-endian `Multiword.radix w₂` limb slice for `assembleLimbsCode`. -/
abbrev assembleIn (d : ℕ) : List (Fin (d + 9)) :=
  registers (r := d + 5) 5 d (by omega)

private def assembleSetSat (d : ℕ) : Code .exact (d + 9) :=
  .seq (.op (.const (assembleSat d) 1)) (.op (.copy (assembleOut d) (assembleLim d)))

private def assembleMulAdd (d : ℕ) (a : Fin (d + 9)) : Code .exact (d + 9) :=
  .seq (.op (.exactBin .mul total (assembleOut d) base))
    (.op (.exactBin .add (assembleOut d) total a))

private def assembleStep (d : ℕ) (a : Fin (d + 9)) : Code .exact (d + 9) :=
  .branch (.eq (assembleSat d) carry) .skip
    (.branch (.lt (assembleQuot d) (assembleOut d)) (assembleSetSat d)
      (.branch (.eq (assembleOut d) (assembleQuot d))
        (.branch (.lt (assembleRem d) a) (assembleSetSat d) (assembleMulAdd d a))
        (assembleMulAdd d a)))

private def assembleLoop (d : ℕ) : List (Fin (d + 9)) → Code .exact (d + 9)
  | [] => .skip
  | a :: as => .seq (assembleStep d a) (assembleLoop d as)

private theorem assembleLoop_isRegOnlyCode (d : ℕ) (ds : List (Fin (d + 9))) :
    IsRegOnlyCode (assembleLoop d ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
    trivial, trivial⟩, ih⟩

private theorem assembleStep_exec {w₂ d lim acc : ℕ} (hw₂ : 2 ≤ w₂) (hlim : Fits w₂ lim)
    {a : Fin (d + 9)} (ha9 : 9 ≤ a.val) {x : Data (d + 9)}
    (hbase : x.regs base = radix w₂) (hcarry : x.regs carry = 1)
    (hlimr : x.regs (assembleLim d) = lim) (hq : x.regs (assembleQuot d) = lim / radix w₂)
    (hrem : x.regs (assembleRem d) = lim % radix w₂) (ha : x.regs a < radix w₂)
    (hsat_le : x.regs (assembleSat d) ≤ 1) (hsat : x.regs (assembleSat d) = 0 ↔ acc ≤ lim)
    (hout : x.regs (assembleOut d) = min acc lim) :
    let acc' := acc * radix w₂ + x.regs a
    ∃ y, ExecWithin w₂ (assembleStep d a) x y 9 ∧
      y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ acc' ≤ lim) ∧
      y.regs (assembleOut d) = min acc' lim ∧ y.mem = x.mem ∧
      ∀ i : Fin (d + 9), i ≠ total → i ≠ assembleOut d → i ≠ assembleSat d →
        y.regs i = x.regs i := by
  intro acc'
  let Post (y : Data (d + 9)) : Prop :=
    y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ acc' ≤ lim) ∧
    y.regs (assembleOut d) = min acc' lim ∧ y.mem = x.mem ∧
    ∀ i : Fin (d + 9), i ≠ total → i ≠ assembleOut d → i ≠ assembleSat d → y.regs i = x.regs i
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  have hdm : lim = lim / radix w₂ * radix w₂ + lim % radix w₂ := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod lim (radix w₂)).symm
  have hsat_code (hgt : lim < acc') : ∃ y, ExecWithin w₂ (assembleSetSat d) x y 2 ∧ Post y := by
    let u := x.set (assembleSat d) 1
    have h1 : ExecWithin (B := .exact) w₂ (.op (.const (assembleSat d) 1)) x u 1 :=
      ExecWithin.const (fits_one (by omega))
    have h2 : ExecWithin (B := .exact) w₂ (.op (.copy (assembleOut d) (assembleLim d))) u
        (u.set (assembleOut d) lim) 1 := (by simp [u, hlimr] : u.regs (assembleLim d) = lim) ▸ .copy
    exact ⟨_, h1.seq h2, by simp [u], by simp [u, Nat.not_le.mpr hgt],
      by simp [u, Nat.min_eq_right hgt.le], rfl, fun i _ ho hs => by simp [u, ho, hs]⟩
  have hmul_code (heq : x.regs (assembleOut d) = acc) (hle : acc' ≤ lim) :
      ∃ y, ExecWithin w₂ (assembleMulAdd d a) x y 2 ∧ Post y := by
    have hne : a ≠ total := by fin_index [total]
    have hmle : acc * radix w₂ ≤ lim := by
      dsimp only [acc'] at hle
      omega
    have hns0 : x.regs (assembleSat d) = 0 := hsat.mpr (by
      dsimp only [acc'] at hle
      nlinarith)
    exact ⟨_, (exactBinWithin (by simp [heq, hbase]) (hlim.of_le hmle)).seq
        (exactBinWithin (by wram_simp [acc']) (hlim.of_le hle)),
      by wram_simp [hns0], by wram_simp [hns0, hle], by wram_simp [Nat.min_eq_left hle], rfl,
      fun i ht ho _ => by wram_simp⟩
  by_cases hs1 : x.regs (assembleSat d) = 1
  · have hgt : lim < acc := Nat.lt_of_not_ge fun h => by rw [hsat.mpr h] at hs1; omega
    have hgt' : lim < acc' := by dsimp only [acc']; nlinarith
    exact ⟨x, (ExecWithin.branch_pos (by change x.regs (assembleSat d) = x.regs carry; omega)
      (Cslib.Program.ExecWithin.skip (T := 0))).mono (by decide), hsat_le,
      by simp [hs1, Nat.not_le.mpr hgt'],
      by rw [hout, Nat.min_eq_right hgt.le, Nat.min_eq_right hgt'.le], rfl, fun _ _ _ _ => rfl⟩
  · have hout_eq : x.regs (assembleOut d) = acc := by
      rw [hout, Nat.min_eq_left (hsat.mp (by omega))]
    have hns1 : ¬(Cond.eq (assembleSat d) carry).Holds x := by
      change x.regs (assembleSat d) ≠ x.regs carry
      omega
    by_cases h1 : lim / radix w₂ < acc
    · obtain ⟨y, hy, hr⟩ := hsat_code
        (by dsimp only [acc']; nlinarith [Nat.mod_lt lim (by omega : 0 < radix w₂)])
      exact ⟨y, (ExecWithin.branch_neg hns1
        (.branch_pos (by simp [Cond.Holds, hq, hout_eq, h1]) hy)).mono (by decide), hr⟩
    · have hn1 : ¬(Cond.lt (assembleQuot d) (assembleOut d)).Holds x := by
        simp [Cond.Holds, hq, hout_eq, h1]
      by_cases h2 : acc = lim / radix w₂
      · have hy2 : (Cond.eq (assembleOut d) (assembleQuot d)).Holds x := by
          simp [Cond.Holds, hq, hout_eq, h2]
        by_cases h3 : lim % radix w₂ < x.regs a
        · obtain ⟨y, hy, hr⟩ := hsat_code (by dsimp only [acc']; nlinarith)
          exact ⟨y, (ExecWithin.branch_neg hns1 (.branch_neg hn1 (.branch_pos hy2
            (.branch_pos (by simp [Cond.Holds, hrem, h3]) hy)))).mono (by decide), hr⟩
        · obtain ⟨y, hy, hr⟩ := hmul_code hout_eq (by dsimp only [acc']; nlinarith)
          exact ⟨y, (ExecWithin.branch_neg hns1 (.branch_neg hn1 (.branch_pos hy2
            (.branch_neg (by simp [Cond.Holds, hrem, h3]) hy)))).mono (by decide), hr⟩
      · obtain ⟨y, hy, hr⟩ := hmul_code hout_eq (by
          have : acc + 1 ≤ lim / radix w₂ := by omega
          dsimp only [acc']
          nlinarith)
        exact ⟨y, (ExecWithin.branch_neg hns1 (.branch_neg hn1
          (.branch_neg (by simp [Cond.Holds, hq, hout_eq, h2]) hy))).mono (by decide), hr⟩

private theorem assembleLoop_exec {w₂ d lim : ℕ} (hw₂ : 2 ≤ w₂) (hlim : Fits w₂ lim)
    (ds : List (Fin (d + 9))) (hds : ∀ i ∈ ds, 9 ≤ i.val) (acc : ℕ) (x : Data (d + 9))
    (hbase : x.regs base = radix w₂) (hcarry : x.regs carry = 1)
    (hlimr : x.regs (assembleLim d) = lim) (hq : x.regs (assembleQuot d) = lim / radix w₂)
    (hrem : x.regs (assembleRem d) = lim % radix w₂) (hbd : Bounded (radix w₂) x ds)
    (hsat_le : x.regs (assembleSat d) ≤ 1) (hsat : x.regs (assembleSat d) = 0 ↔ acc ≤ lim)
    (hout : x.regs (assembleOut d) = min acc lim) :
    let res := ds.foldl (fun a i => a * radix w₂ + x.regs i) acc
    ∃ y, ExecWithin w₂ (assembleLoop d ds) x y (9 * ds.length) ∧
      y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ res ≤ lim) ∧
      y.regs (assembleOut d) = min res lim ∧ y.mem = x.mem ∧
      ∀ i : Fin (d + 9), 9 ≤ i.val → y.regs i = x.regs i := by
  induction ds generalizing acc x with
  | nil => exact ⟨x, Cslib.Program.ExecWithin.skip, hsat_le, hsat, hout, rfl, fun _ _ => rfl⟩
  | cons a ds ih =>
    obtain ⟨z, hz, hzs_le, hzs, hzo, hzm, hzf⟩ := assembleStep_exec hw₂ hlim
      (hds a List.mem_cons_self) hbase hcarry hlimr hq hrem (hbd a List.mem_cons_self)
      hsat_le hsat hout
    have hfr9 : ∀ i : Fin (d + 9), 9 ≤ i.val → z.regs i = x.regs i := fun i hi =>
      hzf i (by fin_index [total]) (by fin_index [assembleOut]) (by fin_index [assembleSat])
    have hfr_lo : ∀ i : Fin (d + 9), i.val ∈ ({1, 2, 4, 7, 8} : Finset ℕ) → z.regs i = x.regs i :=
      fun i hi => by
        refine hzf i ?_ ?_ ?_ <;> intro h <;> subst h <;> simp at hi
    have hds' : ∀ i ∈ ds, 9 ≤ i.val := fun i hi => hds i (List.mem_cons_of_mem a hi)
    obtain ⟨y, hy, hys_le, hys, hyo, hym, hyf⟩ := ih hds' (acc * radix w₂ + x.regs a) z
      ((hfr_lo base (by simp)).trans hbase) ((hfr_lo carry (by simp)).trans hcarry)
      ((hfr_lo (assembleLim d) (by simp)).trans hlimr)
      ((hfr_lo (assembleQuot d) (by simp)).trans hq)
      ((hfr_lo (assembleRem d) (by simp)).trans hrem)
      (fun i hi => hfr9 i (hds' i hi) ▸ hbd i (List.mem_cons_of_mem a hi)) hzs_le hzs hzo
    have hfold : ∀ (l : List (Fin (d + 9))) (s : ℕ), (∀ i ∈ l, 9 ≤ i.val) →
        l.foldl (fun u i => u * radix w₂ + z.regs i) s =
          l.foldl (fun u i => u * radix w₂ + x.regs i) s := fun l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons b bs ihb =>
        intro s hl
        simp only [List.foldl_cons, hfr9 b (hl b List.mem_cons_self)]
        exact ihb _ fun i hi => hl i (List.mem_cons_of_mem b hi)
    rw [hfold ds _ hds'] at hys hyo
    exact ⟨y, (hz.seq hy).mono (by simp; omega), hys_le, hys, hyo, hym.trans hzm,
      fun i hi => (hyf i hi).trans (hfr9 i hi)⟩

private def assembleSatCode (d : ℕ) : Code .exact (d + 9) :=
  .seq radixSetupCode <|
  .seq (.op (.exactBin .div (assembleQuot d) (assembleLim d) base)) <|
  .seq (.op (.exactBin .mod (assembleRem d) (assembleLim d) base)) <|
  .seq (.op (.const (assembleOut d) 0)) <|
  .seq (.op (.const (assembleSat d) 0)) <|
  assembleLoop d (assembleIn d).reverse

private theorem assembleSatCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (assembleSatCode d) :=
  ⟨radixSetupCode_isRegOnlyCode, trivial, trivial, trivial, trivial, assembleLoop_isRegOnlyCode _ _⟩

private theorem assembleSatCode_exec {w₂ d : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (d + 9))
    (hlim : Fits w₂ (x.regs (assembleLim d))) (hbd : Bounded (radix w₂) x (assembleIn d)) :
    let v := value (radix w₂) x (assembleIn d)
    let lim := x.regs (assembleLim d)
    ∃ y, ExecWithin w₂ (assembleSatCode d) x y (9 * d + 9) ∧
      y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ v ≤ lim) ∧
      y.regs (assembleOut d) = min v lim ∧ y.mem = x.mem ∧
      ∀ i ∈ assembleIn d, y.regs i = x.regs i := by
  intro v lim
  have hβ : 0 < radix w₂ := Nat.two_pow_pos _
  obtain ⟨u, hu, hub, huc, hum, huf⟩ := radixSetupCode_exec hw₂ x
  have h9 : ∀ i : Fin (d + 9), 9 ≤ i.val → u.regs i = x.regs i := fun i hi =>
    huf i (by simp [IsDigit]; omega)
  have hul : u.regs (assembleLim d) = lim := huf _ (by simp [IsDigit])
  let u₁ := u.set (assembleQuot d) (lim / radix w₂)
  let u₂ := u₁.set (assembleRem d) (lim % radix w₂)
  let u₃ := u₂.set (assembleOut d) 0
  let u₄ := u₃.set (assembleSat d) 0
  have hs1 : ExecWithin (B := .exact) w₂
      (.op (.exactBin .div (assembleQuot d) (assembleLim d) base)) u u₁ 1 :=
    exactBinWithin (by simp [hul, hub, hβ.ne']) (hlim.of_le (Nat.div_le_self _ _))
  have hs2 : ExecWithin (B := .exact) w₂
      (.op (.exactBin .mod (assembleRem d) (assembleLim d) base)) u₁ u₂ 1 :=
    exactBinWithin (by
      simp [u₁, Function.update_of_ne, Fin.ext_iff, assembleQuot, assembleLim, base, hul, hub,
        hβ.ne']) (hlim.of_le (Nat.mod_le _ _))
  have hs3 : ExecWithin (B := .exact) w₂ (.op (.const (assembleOut d) 0)) u₂ u₃ 1 :=
    ExecWithin.const (fits_zero w₂)
  have hs4 : ExecWithin (B := .exact) w₂ (.op (.const (assembleSat d) 0)) u₃ u₄ 1 :=
    ExecWithin.const (fits_zero w₂)
  have hu₄9 : ∀ i : Fin (d + 9), 9 ≤ i.val → u₄.regs i = x.regs i := fun i hi => by
    wram_simp [u₄, u₃, u₂, u₁]
    exact h9 i hi
  have hds9 : ∀ i ∈ (assembleIn d).reverse, 9 ≤ i.val := fun i hi => by
    have := registers_bounds (List.mem_reverse.mp hi); omega
  obtain ⟨y, hy, hys_le, hys, hyo, hym, hyf⟩ := assembleLoop_exec hw₂ hlim (assembleIn d).reverse
    hds9 0 u₄ (by wram_simp [u₄, u₃, u₂, u₁, hub]) (by wram_simp [u₄, u₃, u₂, u₁, huc])
    (by wram_simp [u₄, u₃, u₂, u₁, hul, lim]) (by wram_simp [u₄, u₃, u₂, u₁, lim])
    (by wram_simp [u₄, u₃, u₂, lim])
    (fun i hi => hu₄9 i (hds9 i hi) ▸ hbd i (List.mem_reverse.mp hi))
    (by simp [u₄]) (by simp [u₄]) (by wram_simp [u₄, u₃]; rfl)
  have hval_eq : (assembleIn d).reverse.foldl (fun a i => a * radix w₂ + u₄.regs i) 0 = v := by
    rw [value_reverse_aux, Nat.zero_mul, Nat.zero_add]
    exact value_congr fun i hi => hu₄9 i (hds9 i (List.mem_reverse.mpr hi))
  rw [hval_eq] at hys hyo
  refine ⟨y, (hu.seq (hs1.seq (hs2.seq (hs3.seq (hs4.seq hy))))).mono
    (by simp [assembleIn, registers]; omega),
    hys_le, hys, hyo, hym.trans hum, fun i hi => (hyf i ?_).trans (hu₄9 i ?_)⟩
  all_goals have := registers_bounds hi; omega

/-- Assemble `d` little-endian `Multiword.radix w₂` digits in `assembleIn d` into a single `w₂`-bit
word in `assembleOut d`, setting `assembleSat d = 0` iff the represented value fits in `w₂` bits
(saturating at `2 ^ w₂ - 1` otherwise). -/
def assembleLimbsCode (d : ℕ) : Code .exact (d + 9) :=
  .seq (.op (.exactWidth total)) <|
  .seq (.op (.const carry 1)) <|
  .seq (.op (.exactBin .sub total total carry)) <|
  .seq (.op (.exactBin .shiftLeft base carry total)) <|
  .seq (.op (.exactBin .sub total base carry)) <|
  .seq (.op (.exactBin .add (assembleLim d) base total)) <|
  assembleSatCode d

/-- `assembleLimbsCode` performs no memory accesses or random sampling. -/
theorem assembleLimbsCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (assembleLimbsCode d) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, assembleSatCode_isRegOnlyCode d⟩

/-- `assembleLimbsCode d` runs in `9 * d + 15` instructions for `2 ≤ w₂` and returns the saturated
value `min (value (radix w₂) x (assembleIn d)) (2 ^ w₂ - 1)` in `assembleOut d`. -/
theorem assembleLimbsCode_exec {w₂ d : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (d + 9))
    (hbd : Bounded (radix w₂) x (assembleIn d)) :
    let v := value (radix w₂) x (assembleIn d)
    ∃ y, ExecWithin w₂ (assembleLimbsCode d) x y (9 * d + 15) ∧
      y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ Fits w₂ v) ∧
      y.regs (assembleOut d) = min v (2 ^ w₂ - 1) ∧ y.mem = x.mem ∧
      ∀ i ∈ assembleIn d, y.regs i = x.regs i := by
  have hp := two_pow_pred_add_pred (show 1 ≤ w₂ by omega)
  have hsh : 1 <<< (w₂ - 1) = 2 ^ (w₂ - 1) := by rw [Nat.shiftLeft_eq, one_mul]
  have h1le : 1 ≤ 2 ^ (w₂ - 1) := Nat.one_le_two_pow
  have hmax : Fits w₂ (2 ^ w₂ - 1) := Nat.sub_lt (Nat.two_pow_pos w₂) Nat.zero_lt_one
  have hpowf : Fits w₂ (2 ^ (w₂ - 1)) := by fits
  have h1f : Fits w₂ 1 := by fits
  have hsubf : Fits w₂ (w₂ - 1) := by fits [fits_self w₂]
  have hsubp : Fits w₂ (2 ^ (w₂ - 1) - 1) := by fits
  wram_exec [assembleLimbsCode, fits_self w₂, h1f, hsubf, hsh, hpowf, h1le, hsubp, hp, hmax]
  have hsat := assembleSatCode_exec hw₂
    ((((((x.set total w₂).set carry 1).set total (w₂ - 1)).set base (2 ^ (w₂ - 1))).set total
      (2 ^ (w₂ - 1) - 1)).set (assembleLim d) (2 ^ w₂ - 1))
    (by simp [hmax]) fun i hi => by
      have := registers_bounds hi
      wram_simp
      exact hbd i hi
  obtain ⟨y, hy, hys_le, hys, hyo, hym, hyf⟩ := hsat
  have hx₆in : ∀ i ∈ assembleIn d,
      ((((((x.set total w₂).set carry 1).set total (w₂ - 1)).set base (2 ^ (w₂ - 1))).set total
        (2 ^ (w₂ - 1) - 1)).set (assembleLim d) (2 ^ w₂ - 1)).regs i = x.regs i := fun i hi => by
    have := registers_bounds hi
    wram_simp
  rw [value_congr hx₆in] at hys hyo
  exact WP.of_execWithin hy ⟨by omega, hys_le,
    by simpa [Fits, Nat.le_sub_one_iff_lt (Nat.two_pow_pos w₂)] using hys,
    by simpa using hyo, hym, fun i hi => (hyf i hi).trans (hx₆in i hi)⟩

/-! ## Section 3: Growing fast path (`w₁ ≤ w₂`) -/

/-- Number of physical registers used by the single-register growing compiler. -/
abbrev singleRegs (r : ℕ) : ℕ := r + 12

/-- Physical register holding logical source register `i` on the growing path. -/
abbrev singleReg (r : ℕ) (i : Fin r) : Fin (singleRegs r) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r 12)⟩

/-- Physical register holding packed-memory anchor `base` on the growing path. -/
abbrev singleBaseReg (r : ℕ) : Fin (singleRegs r) := ⟨r, Nat.lt_add_of_pos_right (by decide)⟩

/-- Physical register holding logical source width `w₁` on the growing path. -/
abbrev singleWidthReg (r : ℕ) : Fin (singleRegs r) := ⟨r + 1, by dsimp [singleRegs]; omega⟩

/-- Scratch window (`10` registers) disjoint from logical registers, `base`, and `w₁`. -/
abbrev singleScratch (r : ℕ) (k : Fin 10) : Fin (singleRegs r) :=
  ⟨r + 2 + k.val, by dsimp [singleRegs]; omega⟩

private theorem singleScratch_injective (r : ℕ) : Function.Injective (singleScratch r) :=
  fun _ _ h => Fin.ext (by simp only [singleScratch, Fin.mk.injEq] at h; omega)

/-- Worst-case instruction dilation per source step on the growing single-register path. -/
abbrev singleStepFactor : ℕ := 57

/-- Simulation invariant connecting source state `src : Data r` at width `w₁` and active prefix `S`
to target state `tgt : Data (singleRegs r)` at width `w₂` (`w₁ ≤ w₂`). -/
structure SingleRel (r base S w₁ w₂ : ℕ) (src : Data r) (tgt : Data (singleRegs r)) : Prop where
  /-- Target registers and memory fit in `w₂` bits. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Source registers fit in `w₁` bits. -/
  src_regs_lt : ∀ i : Fin r, Fits w₁ (src.regs i)
  /-- Base register stores `base`. -/
  base_eq : tgt.regs (singleBaseReg r) = base
  /-- Logical width register stores `w₁`. -/
  width_eq : tgt.regs (singleWidthReg r) = w₁
  /-- Each logical register mirrors its source word verbatim. -/
  reg_eq : ∀ i : Fin r, tgt.regs (singleReg r i) = src.regs i
  /-- Target memory `[base, base + packedWords S w₁ w₂)` tightly packs `src.mem[0, S)`. -/
  packed : PackedMem base S w₁ w₂ src.mem tgt.mem

private def compileBinSingle (isExact : Bool) {r : ℕ} (f : BinOp) (d i j : Fin r) :
    Code .exact (singleRegs r) :=
  let rd := singleReg r d
  let ri := singleReg r i
  let rj := singleReg r j
  let s0 := singleScratch r 0
  if isExact then .op (.exactBin f rd ri rj)
  else match f with
    | .sub => .branch (.lt ri rj) (.op (.const rd 0)) (.op (.exactBin .sub rd ri rj))
    | .div => .seq (.op (.const s0 0))
        (.branch (.eq rj s0) (.op (.const rd 0)) (.op (.exactBin .div rd ri rj)))
    | .mod => .seq (.op (.const s0 0))
        (.branch (.eq rj s0) (.op (.copy rd ri)) (.op (.exactBin .mod rd ri rj)))
    | _ => .op (.exactBin f rd ri rj)

private def compileStandardOpSingle (isExact : Bool) {r : ℕ} :
    (f : StandardOp) → Fin r → (Fin f.arity → Fin r) → Code .exact (singleRegs r)
  | .bin f, d, args => compileBinSingle isExact f d (args (0 : Fin 2)) (args (1 : Fin 2))
  | .width, d, _ => .op (.copy (singleReg r d) (singleWidthReg r))

/-- Compile one source data instruction onto the single-register growing layout (`Code .exact`). -/
def compileOpSingle (isExact : Bool) {r : ℕ} :
    Op (wordBasis isExact) r → Code .exact (singleRegs r)
  | .const d v => .op (.const (singleReg r d) v)
  | .copy d s => .op (.copy (singleReg r d) (singleReg r s))
  | .alu f d args =>
    match isExact, f, args with
    | true, f, args => compileStandardOpSingle true f d args
    | false, f, args => compileStandardOpSingle false f d args
  | .load d a =>
    .seq (.op (.copy (singleScratch r 0) (singleBaseReg r))) <|
    .seq (.op (.copy (singleScratch r 1) (singleReg r a))) <|
    .seq (.op (.copy (singleScratch r 9) (singleWidthReg r))) <|
    .seq (readWordSingleCode.rename (singleScratch r)) <|
    .op (.copy (singleReg r d) (singleScratch r 2))
  | .store a s =>
    .seq (.op (.copy (singleScratch r 0) (singleBaseReg r))) <|
    .seq (.op (.copy (singleScratch r 1) (singleReg r a))) <|
    .seq (.op (.copy (singleScratch r 2) (singleReg r s))) <|
    .seq (.op (.copy (singleScratch r 9) (singleWidthReg r))) <|
    writeWordSingleCode.rename (singleScratch r)

/-- Writing a `w₁`-fitting value to register `d` preserves `SingleRel` when `w₁ ≤ w₂`. -/
theorem singleRel_set {r base S w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt) (d : Fin r) {v : ℕ}
    (hv : Fits w₁ v) : SingleRel r base S w₁ w₂ (src.set d v) (tgt.set (singleReg r d) v) where
  tgt_bounded := hrel.tgt_bounded.set (hv.mono hle)
  src_regs_lt i := by by_cases h : i = d <;> simp [h, hv, hrel.src_regs_lt]
  base_eq := by simpa [singleBaseReg, singleReg, Nat.ne_of_gt d.isLt] using hrel.base_eq
  width_eq := by simpa [singleWidthReg, singleReg, Nat.ne_of_gt (by omega : d.val < r + 1)]
    using hrel.width_eq
  reg_eq i := by
    by_cases h : i = d
    · subst h; simp
    · have hne : singleReg r i ≠ singleReg r d := fun he =>
        h (Fin.ext (by simpa [singleReg] using congrArg Fin.val he))
      simp [Function.update_of_ne hne, Function.update_of_ne h, hrel.reg_eq]
  packed := hrel.packed

private theorem singleRel_set_scratch {r base S w₁ w₂ : ℕ} {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt) (k : Fin 10) {v : ℕ}
    (hv : Fits w₂ v) : SingleRel r base S w₁ w₂ src (tgt.set (singleScratch r k) v) where
  tgt_bounded := hrel.tgt_bounded.set hv
  src_regs_lt := hrel.src_regs_lt
  base_eq := by simpa [show singleBaseReg r ≠ singleScratch r k by fin_index] using hrel.base_eq
  width_eq := by simpa [show singleWidthReg r ≠ singleScratch r k by fin_index] using hrel.width_eq
  reg_eq i := by simpa [show singleReg r i ≠ singleScratch r k by fin_index] using hrel.reg_eq i
  packed := hrel.packed

private theorem compileBinSingle_execBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hle : w₁ ≤ w₂) (f : BinOp) (d i j : Fin r) {src : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) {v : ℕ}
    (hev : evalWordBin isExact f (src.regs i) (src.regs j) = some v) (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileBinSingle isExact f d i j) tgt y 4 ∧
      SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S w₁ w₂
  have hexact (hf : f.evalExact (src.regs i) (src.regs j) = some v) :
      ∃ y, ExecBounded w₂ L (.op (.exactBin f (singleReg r d) (singleReg r i) (singleReg r j)))
          tgt y 4 ∧
        SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
    ⟨_, (exactBinBounded (by rw [hrel.reg_eq, hrel.reg_eq]; exact hf) (hv.mono hle)).mono
        (by omega), singleRel_set hle hrel d hv, fun _ _ => rfl⟩
  have hdivMod (zCode : Code .exact (singleRegs r)) (zVal : ℕ) (hzf : Fits w₁ zVal)
      (hzeq : src.regs j = 0 → v = zVal)
      (hnzeq : src.regs j ≠ 0 → f.evalExact (src.regs i) (src.regs j) = some v)
      (hzexec : ∀ t0 : Data (singleRegs r), SingleRel r base S w₁ w₂ src t0 →
        ExecBounded w₂ L zCode t0 (t0.set (singleReg r d) zVal) 1) :
      ∃ y, ExecBounded w₂ L (.seq (.op (.const (singleScratch r 0) 0))
          (.branch (.eq (singleReg r j) (singleScratch r 0)) zCode
            (.op (.exactBin f (singleReg r d) (singleReg r i) (singleReg r j))))) tgt y 4 ∧
        SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
    let t0 := tgt.set (singleScratch r 0) 0
    have ht0 := singleRel_set_scratch hrel 0 (fits_zero w₂)
    by_cases hz : src.regs j = 0
    · rw [hzeq hz]
      exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
        (.branch_pos (by simp [ht0.reg_eq, hz]) (hzexec t0 ht0))).mono (by omega),
        singleRel_set hle ht0 d hzf, fun _ _ => rfl⟩
    · exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
        (.branch_neg (by simp [ht0.reg_eq, hz])
          (exactBinBounded (by rw [ht0.reg_eq, ht0.reg_eq]; exact hnzeq hz) (hv.mono hle)))).mono
        (by omega), singleRel_set hle ht0 d hv, fun _ _ => rfl⟩
  cases isExact
  · simp only [evalWordBin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
    subst hev
    cases f with
    | sub =>
      by_cases hlt : src.regs i < src.regs j
      · rw [show BinOp.sub.eval (src.regs i) (src.regs j) = 0 by simp; omega]
        exact ⟨_, (ExecBounded.branch_pos (by simp [hrel.reg_eq, hlt])
          (ExecBounded.const (fits_zero w₂))).mono (by omega),
          singleRel_set hle hrel d (fits_zero w₁), fun _ _ => rfl⟩
      · exact ⟨_, (ExecBounded.branch_neg (by simp [hrel.reg_eq, hlt])
          (exactBinBounded (by rw [hrel.reg_eq, hrel.reg_eq]; simp [Nat.le_of_not_lt hlt])
            (hv.mono hle))).mono (by omega), singleRel_set hle hrel d hv, fun _ _ => rfl⟩
    | div =>
      exact hdivMod _ 0 (fits_zero w₁) (fun hz => by simp [hz]) (fun hz => by simp [hz])
        (fun _ _ => ExecBounded.const (fits_zero w₂))
    | mod =>
      exact hdivMod _ (src.regs i) (hrel.src_regs_lt i) (fun hz => by simp [hz])
        (fun hz => by simp [hz]) (fun _ ht0 => copyEq (ht0.reg_eq i))
    | add | mul | and | or | xor | shiftLeft | shiftRight => exact hexact rfl
  · simp only [evalWordBin, ↓reduceIte] at hev
    exact hexact hev

private theorem singleRel_of_scratch {r base S w₁ w₂ : ℕ} {src src' : Data r}
    {tgt : Data (singleRegs r)} {y : Data 10} (hrel : SingleRel r base S w₁ w₂ src tgt)
    (hyb : (y.extend (singleScratch r) tgt).Bounded w₂) (hsrc' : ∀ i, Fits w₁ (src'.regs i))
    (hregs : ∀ i, src'.regs i = src.regs i) (hpack : PackedMem base S w₁ w₂ src'.mem y.mem) :
    SingleRel r base S w₁ w₂ src' (y.extend (singleScratch r) tgt) where
  tgt_bounded := hyb
  src_regs_lt := hsrc'
  base_eq := by
    simpa [Data.extend, Function.extend_apply' _ _ _
      (show ¬∃ k, singleScratch r k = singleBaseReg r from fun ⟨k, hk⟩ => by fin_index)]
      using hrel.base_eq
  width_eq := by
    simpa [Data.extend, Function.extend_apply' _ _ _
      (show ¬∃ k, singleScratch r k = singleWidthReg r from fun ⟨k, hk⟩ => by fin_index)]
      using hrel.width_eq
  reg_eq i := by
    simpa [Data.extend, Function.extend_apply' _ _ _
      (show ¬∃ k, singleScratch r k = singleReg r i from fun ⟨k, hk⟩ => by fin_index), hregs i]
      using hrel.reg_eq i
  packed := hpack

private theorem singleCopyScratch_exec {r base S w₁ w₂ L : ℕ} {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt) (k : Fin 10)
    (s : Fin (singleRegs r)) {v : ℕ} (hs : tgt.regs s = v) :
    ExecBounded (B := .exact) w₂ L (.op (.copy (singleScratch r k) s)) tgt
      (tgt.set (singleScratch r k) v) 1 ∧
      SingleRel r base S w₁ w₂ src (tgt.set (singleScratch r k) v) :=
  ⟨copyEq hs, singleRel_set_scratch hrel k (hs ▸ hrel.tgt_bounded.1 s)⟩

/-- Every frontier-bounded source data instruction over `wordBasis isExact` is simulated by
`compileOpSingle` within `singleStepFactor` (`57`) exact-basis instructions under the tight frontier
`base + packedWords S w₁ w₂`, preserving all memory strictly below `base`. -/
theorem compileOpSingle_execBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {o : Op (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (hb : o.BoundedAccess S src)
    (he : o.eval w₁ src = some src') :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpSingle isExact o) tgt y
        singleStepFactor ∧
      SingleRel r base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S w₁ w₂
  have hsinj := singleScratch_injective r
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    exact ⟨_, (ExecBounded.const (hv.mono hle)).mono (by decide),
      singleRel_set hle hrel d hv, fun _ _ => rfl⟩
  | copy d s =>
    cases he
    exact ⟨_, (hrel.reg_eq s ▸ ExecBounded.copy).mono (by decide),
      singleRel_set hle hrel d (hrel.src_regs_lt s), fun _ _ => rfl⟩
  | alu f d args =>
    obtain ⟨v, hv_int, hv, rfl⟩ := Op.eval_alu_eq_some.mp he
    cases isExact <;> cases f with
    | width =>
      cases hv_int
      exact ⟨_, (copyEq hrel.width_eq).mono (by decide),
        singleRel_set hle hrel d hv, fun _ _ => rfl⟩
    | bin f =>
      first
      | exact (compileBinSingle_execBounded (isExact := false) hle f d (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hx, hr, hm⟩ => ⟨hx.mono (by decide), hr, hm⟩
      | exact (compileBinSingle_execBounded (isExact := true) hle f d (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hx, hr, hm⟩ => ⟨hx.mono (by decide), hr, hm⟩
  | load d a =>
    cases he
    obtain ⟨h0, hr0⟩ := singleCopyScratch_exec (L := L) hrel 0 _ hrel.base_eq
    obtain ⟨h1, hr1⟩ := singleCopyScratch_exec (L := L) hr0 1 _ (hr0.reg_eq a)
    obtain ⟨h2, hr2⟩ := singleCopyScratch_exec (L := L) hr1 9 _ hr1.width_eq
    set t2 := ((tgt.set (singleScratch r 0) base).set (singleScratch r 1) (src.regs a)).set
      (singleScratch r 9) w₁
    obtain ⟨y, hy, hym, _, _, hy2⟩ := readWordSingleCode_execBounded
      (x := t2.comap (singleScratch r)) hw₂ hle hb hfit (hr2.tgt_bounded.comap _)
      (by simp [t2, hsinj.ne (by decide : (0 : Fin 10) ≠ 9),
        hsinj.ne (by decide : (0 : Fin 10) ≠ 1)])
      (by simp [t2, hsinj.ne (by decide : (1 : Fin 10) ≠ 9)]) (by simp [t2])
    have hrn := hy.rename hsinj
    have hrel' := singleRel_of_scratch (src' := src) hr2 (hrn.bounded hr2.tgt_bounded)
      hrel.src_regs_lt (fun _ => rfl) (by simpa [t2, hym] using hrel.packed)
    have hext2 : (y.extend (singleScratch r) t2).regs (singleScratch r 2) = src.mem (src.regs a) :=
      (hsinj.extend_apply y.regs t2.regs 2).trans (hy2.trans (hrel.packed.read_eq _ hb))
    exact ⟨_, (h0.seq (h1.seq (h2.seq (hrn.seq (copyEq (d := singleReg r d) hext2))))).mono
        (by decide),
      singleRel_set hle hrel' d (hrel.packed.read_eq _ hb ▸ readWord_lt base w₁ w₂ tgt.mem _),
      fun _ _ => by simp [t2, hym]⟩
  | store a s =>
    cases he
    obtain ⟨h0, hr0⟩ := singleCopyScratch_exec (L := L) hrel 0 _ hrel.base_eq
    obtain ⟨h1, hr1⟩ := singleCopyScratch_exec (L := L) hr0 1 _ (hr0.reg_eq a)
    obtain ⟨h2, hr2⟩ := singleCopyScratch_exec (L := L) hr1 2 _ (hr1.reg_eq s)
    obtain ⟨h3, hr3⟩ := singleCopyScratch_exec (L := L) hr2 9 _ hr2.width_eq
    set t3 := (((tgt.set (singleScratch r 0) base).set (singleScratch r 1) (src.regs a)).set
      (singleScratch r 2) (src.regs s)).set (singleScratch r 9) w₁
    obtain ⟨y, hy, hym, _⟩ := writeWordSingleCode_execBounded
      (x := t3.comap (singleScratch r)) hw₂ hle hb hfit (hr3.tgt_bounded.comap _)
      (by change t3.regs (singleScratch r 0) = base; simp [t3, Fin.ext_iff])
      (by change t3.regs (singleScratch r 1) = src.regs a; simp [t3, Fin.ext_iff])
      (by change t3.regs (singleScratch r 2) = src.regs s; simp [t3, Fin.ext_iff])
      (by change t3.regs (singleScratch r 9) = w₁; simp [t3])
    have hrn := h0.seq (h1.seq (h2.seq (h3.seq (hy.rename hsinj))))
    exact ⟨_, hrn.mono (by decide),
      singleRel_of_scratch hr3 (hrn.bounded hrel.tgt_bounded) hrel.src_regs_lt (fun _ => rfl)
        (by simpa [t3, hym] using hrel.packed.write hw₂ hb (hrel.src_regs_lt s)),
      fun _ ha => by simpa [t3, hym] using writeWord_outside hw₂ tgt.mem hb (src.regs s) (.inl ha)⟩

/-- Compile a structured program onto the single-register growing layout using caller-supplied
`compileRand` for `Code.rand` nodes (reused by randomized word-size simulation). -/
def compileCodeSingleWithRand (isExact : Bool) {r : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (singleRegs r)) :
    Code (wordBasis isExact) r → Code .exact (singleRegs r)
  | .skip => .skip
  | .op o => compileOpSingle isExact o
  | .rand d s => compileRand d s
  | .seq c₁ c₂ =>
    .seq (compileCodeSingleWithRand isExact compileRand c₁)
      (compileCodeSingleWithRand isExact compileRand c₂)
  | .branch t p q =>
    .branch (t.rename (singleReg r)) (compileCodeSingleWithRand isExact compileRand p)
      (compileCodeSingleWithRand isExact compileRand q)
  | .loop t body =>
    .loop (t.rename (singleReg r)) (compileCodeSingleWithRand isExact compileRand body)
  | .loopUntil t body =>
    .loopUntil (t.rename (singleReg r)) (compileCodeSingleWithRand isExact compileRand body)

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.skip`. -/
@[simp] theorem compileCodeSingleWithRand_skip (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) :
    compileCodeSingleWithRand isExact f .skip = .skip := by
  unfold compileCodeSingleWithRand; rfl

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.op`. -/
@[simp] theorem compileCodeSingleWithRand_op (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (o : Op (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.op o) = compileOpSingle isExact o := by
  unfold compileCodeSingleWithRand; rfl

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.rand`. -/
@[simp] theorem compileCodeSingleWithRand_rand (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (d s : Fin r) :
    compileCodeSingleWithRand isExact f (.rand d s) = f d s := by
  unfold compileCodeSingleWithRand; rfl

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.seq`. -/
@[simp] theorem compileCodeSingleWithRand_seq (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (c₁ c₂ : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.seq c₁ c₂) =
      .seq (compileCodeSingleWithRand isExact f c₁) (compileCodeSingleWithRand isExact f c₂) := by
  rw [compileCodeSingleWithRand]

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.branch`. -/
@[simp] theorem compileCodeSingleWithRand_branch (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (t : Cond r)
    (p q : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.branch t p q) =
      .branch (t.rename (singleReg r)) (compileCodeSingleWithRand isExact f p)
        (compileCodeSingleWithRand isExact f q) := by
  rw [compileCodeSingleWithRand]

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.loop`. -/
@[simp] theorem compileCodeSingleWithRand_loop (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.loop t body) =
      .loop (t.rename (singleReg r)) (compileCodeSingleWithRand isExact f body) := by
  rw [compileCodeSingleWithRand]

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileCodeSingleWithRand_loopUntil (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.loopUntil t body) =
      .loopUntil (t.rename (singleReg r)) (compileCodeSingleWithRand isExact f body) := by
  rw [compileCodeSingleWithRand]

/-- Deterministic specialization of `compileCodeSingleWithRand`, forwarding `Code.rand` to a target
`Code.rand` instruction (which faults under deterministic execution). -/
def compileCodeSingle (isExact : Bool) {r : ℕ} :
    Code (wordBasis isExact) r → Code .exact (singleRegs r) :=
  compileCodeSingleWithRand isExact fun d s => .rand (singleReg r d) (singleReg r s)

private theorem cond_holds_single {r base S w₁ w₂ : ℕ} {src : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (t : Cond r) :
    (t.rename (singleReg r)).Holds tgt ↔ t.Holds src := by
  cases t <;> simp [Cond.rename, Cond.Holds, hrel.reg_eq]

/-- Frontier-bounded simulation of `compileCodeSingleWithRand` for `w₁ ≤ w₂` and `0 < w₂` (valid for
any `compileRand` hook, since `ExecBoundedExact` never executes `Code.rand`). -/
theorem compileCodeSingleWithRand_execBounded {isExact : Bool} {r base S w₁ w₂ n : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (singleRegs r))
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeSingleWithRand isExact compileRand c) tgt y (singleStepFactor * n) ∧
      SingleRel r base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  induction h generalizing tgt with
  | skip => exact ⟨tgt, ExecBoundedExact.skip.within, hrel, fun _ _ => rfl⟩
  | op hb ho =>
    simpa [Nat.mul_one] using compileOpSingle_execBounded hw₂ hle hfit hrel hb ho
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u, hu, hru, hmu⟩ := ih₁ hrel
    obtain ⟨y, hy, hry, hmy⟩ := ih₂ hru
    exact ⟨y, (hu.seq hy).mono (by dsimp [singleStepFactor]; omega), hry,
      fun a ha => (hmy a ha).trans (hmu a ha)⟩
  | branch_pos ht _ ih =>
    obtain ⟨y, hy, hry, hmy⟩ := ih hrel
    exact ⟨y, (ExecBounded.branch_pos ((cond_holds_single hrel _).mpr ht) hy).mono
      (by dsimp [singleStepFactor]; omega), hry, hmy⟩
  | branch_neg ht _ ih =>
    obtain ⟨y, hy, hry, hmy⟩ := ih hrel
    exact ⟨y, (ExecBounded.branch_neg (mt (cond_holds_single hrel _).mp ht) hy).mono
      (by dsimp [singleStepFactor]; omega), hry, hmy⟩
  | loop_exit ht =>
    exact ⟨tgt, (ExecBounded.loop_exit (mt (cond_holds_single hrel _).mp ht)).mono (by decide),
      hrel, fun _ _ => rfl⟩
  | loop_iter ht _ _ ihb ihl =>
    obtain ⟨u, hu, hru, hmu⟩ := ihb hrel
    obtain ⟨y, hy, hry, hmy⟩ := ihl hru
    exact ⟨y, (ExecBounded.loop_iter ((cond_holds_single hrel _).mpr ht) hu hy).mono
      (by dsimp [singleStepFactor]; omega), hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩
  | loopUntil_exit ht =>
    exact ⟨tgt, (ExecBoundedExact.loopUntil_exit ((cond_holds_single hrel _).mpr ht)).within.mono
      (by decide), hrel, fun _ _ => rfl⟩
  | loopUntil_iter ht _ _ ihb ihl =>
    obtain ⟨u, hu, hru, hmu⟩ := ihb hrel
    obtain ⟨y, ⟨m₁, hm₁, he₁⟩, hry, hmy⟩ := ihl hru
    obtain ⟨m₀, hm₀, he₀⟩ := hu
    exact ⟨y, ⟨m₀ + m₁ + 2, by dsimp [singleStepFactor]; nlinarith, ExecBoundedExact.loopUntil_iter
      (mt (cond_holds_single hrel _).mp ht) he₀ he₁⟩, hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩

/-- Frontier-bounded simulation of deterministic `compileCodeSingle` for `w₁ ≤ w₂` and `0 < w₂`. -/
theorem compileCodeSingle_execBounded {isExact : Bool} {r base S w₁ w₂ n : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCodeSingle isExact c) tgt y
        (singleStepFactor * n) ∧
      SingleRel r base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileCodeSingleWithRand_execBounded _ hw₂ hle hfit hrel h

/-! ## Section 4: Multi-limb general / shrinking path (`w₁ ≤ C * w₂`, `2 ≤ w₂`) -/

/-- Scratch register count shared by every multi-limb subroutine of limb width `d`. -/
abbrev multiScratchCount (d : ℕ) : ℕ := 7 * d + 14

/-- Total physical registers for `r` logical registers stored as `d` half-word limbs each. -/
abbrev multiRegs (r d : ℕ) : ℕ := r * d + 4 + multiScratchCount d

/-- Physical register storing limb `k` (little-endian) of logical register `i`. -/
abbrev multiLimb (r d : ℕ) (i : Fin r) (k : Fin d) : Fin (multiRegs r d) :=
  ⟨i.val * d + k.val, by
    have : (i.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d i.isLt
    rw [Nat.add_one_mul] at this
    dsimp [multiRegs, multiScratchCount]
    omega⟩

/-- Little-endian list of the `d` limb registers backing logical register `i`. -/
abbrev multiLimbList (r d : ℕ) (i : Fin r) : List (Fin (multiRegs r d)) :=
  List.ofFn (multiLimb r d i)

/-- Physical register storing packed-memory anchor `base` on the multi-limb path. -/
abbrev multiBaseReg (r d : ℕ) : Fin (multiRegs r d) :=
  ⟨r * d, by dsimp [multiRegs, multiScratchCount]; omega⟩

/-- Physical register storing logical width `w₁` on the multi-limb path. -/
abbrev multiWidthReg (r d : ℕ) : Fin (multiRegs r d) :=
  ⟨r * d + 1, by dsimp [multiRegs, multiScratchCount]; omega⟩

/-- Physical register receiving the Boolean condition flag (`0` or `1`) in `compileCondMulti`. -/
abbrev multiCondReg (r d : ℕ) : Fin (multiRegs r d) :=
  ⟨r * d + 2, by dsimp [multiRegs, multiScratchCount]; omega⟩

/-- Physical register set to `1` alongside `multiCondReg` by `compileCondMulti`. -/
abbrev multiOneReg (r d : ℕ) : Fin (multiRegs r d) :=
  ⟨r * d + 3, by dsimp [multiRegs, multiScratchCount]; omega⟩

/-- Scratch window of `multiScratchCount d` registers disjoint from all logical limbs and control
registers. -/
abbrev multiScratch (r d : ℕ) (k : Fin (multiScratchCount d)) : Fin (multiRegs r d) :=
  ⟨r * d + 4 + k.val, by dsimp [multiRegs, multiScratchCount] at k ⊢; omega⟩

/-- Embed an `m`-register multi-limb subroutine prefix (`m ≤ multiScratchCount d`) into the
scratch window of `multiRegs r d`. -/
abbrev scratchEmbed (r d m : ℕ) (hm : m ≤ 7 * d + 14) : Fin m → Fin (multiRegs r d) :=
  fun k => ⟨r * d + 4 + k.val, by dsimp [multiRegs, multiScratchCount]; omega⟩

/-- `scratchEmbed r d m hm` is injective. -/
theorem scratchEmbed_injective (r d m : ℕ) (hm : m ≤ 7 * d + 14) :
    Function.Injective (scratchEmbed r d m hm) := by
  fin_index

/-- Every logical limb register lies strictly below index `r * d`. -/
theorem multiLimb_lt (r d : ℕ) (i : Fin r) (k : Fin d) : (multiLimb r d i k).val < r * d := by
  dsimp only [multiLimb]
  stride_omega

/-- `multiLimb r d i` is injective across the `d` limb positions. -/
theorem multiLimb_injective (r d : ℕ) (i : Fin r) : Function.Injective (multiLimb r d i) := by
  fin_index

/-- Distinct logical registers occupy disjoint limb registers. -/
theorem multiLimb_ne_of_ne (r d : ℕ) {i j : Fin r} (hne : i ≠ j) (k l : Fin d) :
    multiLimb r d i k ≠ multiLimb r d j l := by
  intro h
  have hv : i.val * d + k.val = j.val * d + l.val := congrArg Fin.val h
  have hne' : i.val ≠ j.val := Fin.val_ne_of_ne hne
  stride_omega

/-- Contiguous `len`-register slice inside the scratch window of `multiRegs r d` starting at
offset `off`. -/
abbrev scratchSlice (r d off len : ℕ) (h : off + len ≤ 7 * d + 14) :
    Fin len → Fin (multiRegs r d) :=
  fun k => ⟨r * d + 4 + off + k.val, by dsimp [multiRegs, multiScratchCount]; omega⟩

private theorem scratchSlice_injective (r d off len : ℕ) (h : off + len ≤ 7 * d + 14) :
    Function.Injective (scratchSlice r d off len h) := by
  fin_index

/-- Copy logical register `i`'s `d` limbs into scratch slots `off .. off + d - 1`. -/
def copyToScratch (r d : ℕ) (i : Fin r) (off : ℕ) (h : off + d ≤ 7 * d + 14) :
    Code .exact (multiRegs r d) :=
  copyBank (multiLimb r d i) (scratchSlice r d off d h) (multiScratch r d ⟨0,
    by dsimp [multiScratchCount]; omega⟩)

/-- Copy scratch slots `off .. off + d - 1` into logical register `dst`'s `d` limbs. -/
def copyFromScratch (r d : ℕ) (off : ℕ) (h : off + d ≤ 7 * d + 14) (dst : Fin r) :
    Code .exact (multiRegs r d) :=
  copyBank (scratchSlice r d off d h) (multiLimb r d dst) (multiScratch r d ⟨0,
    by dsimp [multiScratchCount]; omega⟩)

/-- Compiled instruction count of `copyToScratch`. -/
@[simp] theorem copyToScratch_size (r d : ℕ) (i : Fin r) (off : ℕ) (h : off + d ≤ 7 * d + 14) :
    (copyToScratch r d i off h).size = d + 1 :=
  copyBank_size _ _ _

/-- `copyToScratch` uses only register instructions. -/
theorem copyToScratch_isRegOnlyCode (r d : ℕ) (i : Fin r) (off : ℕ) (h : off + d ≤ 7 * d + 14) :
    IsRegOnlyCode (copyToScratch r d i off h) :=
  copyBank_isRegOnlyCode _ _ _

/-- `copyFromScratch` uses only register instructions. -/
theorem copyFromScratch_isRegOnlyCode (r d : ℕ) (off : ℕ) (h : off + d ≤ 7 * d + 14) (dst : Fin r) :
    IsRegOnlyCode (copyFromScratch r d off h dst) :=
  copyBank_isRegOnlyCode _ _ _

/-- Worst-case instruction dilation per source step on the multi-limb path for ratio bound `C`
(`d = 3 * C` limbs) and compile-time literal bit-length cap `maxBits` (`maxConstBits c`). -/
@[expose] def multiStepFactor (C maxBits : ℕ) : ℕ :=
  let d := 3 * C
  divModSteps d d + 65 * d + (4 * d + 1) * maxBits + 40

/-- Simulation invariant connecting source state `src : Data r` at width `w₁` and active prefix `S`
to multi-limb target state `tgt : Data (multiRegs r d)` at width `w₂`. -/
structure MultiRel (r d base S w₁ w₂ : ℕ) (src : Data r) (tgt : Data (multiRegs r d)) : Prop where
  /-- Target registers and memory fit in `w₂` bits. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Each source register holds a `w₁`-bit word. -/
  src_regs_lt : ∀ i : Fin r, Fits w₁ (src.regs i)
  /-- Base register stores `base`. -/
  base_eq : tgt.regs (multiBaseReg r d) = base
  /-- Logical width register stores `w₁`. -/
  width_eq : tgt.regs (multiWidthReg r d) = w₁
  /-- Every logical register's `d` limbs are digits strictly below `Multiword.radix w₂`. -/
  limbs_bounded : ∀ i : Fin r, Bounded (radix w₂) tgt (multiLimbList r d i)
  /-- Every logical register's `d` little-endian digits decode to `src.regs i`. -/
  reg_eq : ∀ i : Fin r, value (radix w₂) tgt (multiLimbList r d i) = src.regs i
  /-- Target memory `[base, base + packedWords S w₁ w₂)` tightly packs `src.mem[0, S)`. -/
  packed : PackedMem base S w₁ w₂ src.mem tgt.mem

/-- `MultiRel` is preserved when memory and registers strictly below `r * d + 2` are unchanged. -/
theorem multiRel_frame_ge {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x y : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (hyb : y.Bounded w₂)
    (hregs : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 → y.regs j = x.regs j)
    (hmem : y.mem = x.mem) : MultiRel r d base S w₁ w₂ src y where
  tgt_bounded := hyb
  src_regs_lt := hrel.src_regs_lt
  base_eq := (hregs _ (by simp)).trans hrel.base_eq
  width_eq := (hregs _ (by simp)).trans hrel.width_eq
  limbs_bounded i j hj := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
    rw [hregs _ (Nat.lt_trans (multiLimb_lt r d i k) (by omega))]
    exact hrel.limbs_bounded i _ hj
  reg_eq i := (value_congr fun j hj => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
    exact hregs _ (Nat.lt_trans (multiLimb_lt r d i k) (by omega))).trans (hrel.reg_eq i)
  packed := hmem ▸ hrel.packed

attribute [local wram_arith] multiScratchCount multiRegs multiStepFactor divModSteps

/-- `copyToScratch` copies logical register `i`'s `d` limbs into `scratchSlice r d off d h` in
`d + 1` register-only instructions, preserving memory and all registers outside that slice. -/
theorem copyToScratch_exec {r d w₂ L off : ℕ} (h : off + d ≤ 7 * d + 14) (i : Fin r)
    (x : Data (multiRegs r d)) :
    ∃ y, ExecBounded w₂ L (copyToScratch r d i off h) x y (d + 1) ∧ y.mem = x.mem ∧
      (List.ofFn (scratchSlice r d off d h)).map y.regs = (multiLimbList r d i).map x.regs ∧
      ∀ j : Fin (multiRegs r d), j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val →
        y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, hout, hfr⟩ := copyBank_execBounded (multiLimb r d i) (scratchSlice r d off d h)
    (multiScratch r d ⟨0, by wram_omega⟩) (scratchSlice_injective r d off d h)
    (fun k l he => by
      have hlt := multiLimb_lt r d i k
      have hv : (multiLimb r d i k).val = r * d + 4 + off + l.val := congrArg Fin.val he
      omega) w₂ L x
  exact ⟨y, hy, hm, by simp [List.map_ofFn, Function.comp_def, hout],
    fun j hj => hfr j fun k hk => by fin_index [scratchSlice]⟩

private theorem copyToScratch_rel_exec {r d base S w₁ w₂ L off : ℕ}
    (h : off + d ≤ 7 * d + 14) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (i : Fin r) :
    ∃ y, ExecBounded w₂ L (copyToScratch r d i off h) x y (d + 1) ∧
      MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
      (List.ofFn (scratchSlice r d off d h)).map y.regs = (multiLimbList r d i).map x.regs ∧
      ∀ j : Fin (multiRegs r d), j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val →
        y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, hmap, hfr⟩ := copyToScratch_exec (w₂ := w₂) (L := L) h i x
  exact ⟨y, hy, multiRel_frame_ge hrel (hy.bounded hrel.tgt_bounded)
    (fun j hj => hfr j (.inl (by omega))) hm, hm, hmap, hfr⟩

private theorem multiRel_set_scratch {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (k : Fin (multiScratchCount d)) {v : ℕ}
    (hv : Fits w₂ v) : MultiRel r d base S w₁ w₂ src (x.set (multiScratch r d k) v) :=
  multiRel_frame_ge hrel (hrel.tgt_bounded.set hv)
    (fun j hj => Function.update_of_ne (by dsimp [multiScratch]; fin_index) _ _) rfl

private theorem multiRel_update_limb {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x y : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r) {v : ℕ}
    (hv : Fits w₁ v) (hyb : y.Bounded w₂) (hym : y.mem = x.mem)
    (hfr : ∀ a : Fin (multiRegs r d), (∀ l : Fin d, multiLimb r d dst l ≠ a) → y.regs a = x.regs a)
    (hbd : Bounded (radix w₂) y (multiLimbList r d dst))
    (hval : value (radix w₂) y (multiLimbList r d dst) = v) :
    MultiRel r d base S w₁ w₂ (src.set dst v) y where
  tgt_bounded := hyb
  src_regs_lt i := by by_cases hi : i = dst <;> simp [hi, hv, hrel.src_regs_lt]
  base_eq := (hfr _ fun k hk => by have := multiLimb_lt r d dst k; fin_index).trans hrel.base_eq
  width_eq := (hfr _ fun k hk => by have := multiLimb_lt r d dst k; fin_index).trans hrel.width_eq
  limbs_bounded i := by
    by_cases hi : i = dst
    · subst hi
      exact hbd
    · intro j hj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      rw [hfr _ fun l => multiLimb_ne_of_ne r d (Ne.symm hi) l k]
      exact hrel.limbs_bounded i _ hj
  reg_eq i := by
    by_cases hi : i = dst
    · subst hi
      simpa using hval
    · simpa [hi] using (value_congr fun j hj => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
        exact hfr _ fun l => multiLimb_ne_of_ne r d (Ne.symm hi) l k).trans (hrel.reg_eq i)
  packed := hym ▸ hrel.packed

/-- `copyFromScratch` writes the `d` radix digits stored in `scratchSlice r d off d h` into logical
register `dst`, updating `MultiRel` to `src.set dst v` in `d + 1` instructions. -/
theorem copyFromScratch_exec {r d base S w₁ w₂ L off v : ℕ}
    (h : off + d ≤ 7 * d + 14) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r) (hv : Fits w₁ v)
    (hbd : Bounded (radix w₂) x (List.ofFn (scratchSlice r d off d h)))
    (hval : value (radix w₂) x (List.ofFn (scratchSlice r d off d h)) = v) :
    ∃ y, ExecBounded w₂ L (copyFromScratch r d off h dst) x y (d + 1) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hm, hout, hfr⟩ := copyBank_execBounded (scratchSlice r d off d h)
    (multiLimb r d dst) (multiScratch r d ⟨0, by wram_omega⟩) (multiLimb_injective r d dst)
    (fun k l he => by
      have hlt := multiLimb_lt r d dst l
      have hv : r * d + 4 + off + k.val = (multiLimb r d dst l).val := congrArg Fin.val he
      omega) w₂ L x
  have hmap : (multiLimbList r d dst).map y.regs =
      (List.ofFn (scratchSlice r d off d h)).map x.regs := by
    simp [List.map_ofFn, Function.comp_def, hout]
  exact ⟨y, hy, multiRel_update_limb hrel dst hv (hy.bounded hrel.tgt_bounded) hm hfr
    (bounded_of_map_eq hmap hbd) ((value_of_map_eq hmap).trans hval), hm⟩

/-- Reading a contiguous slice through `x.comap (scratchEmbed r d m hm)` matches `scratchSlice`. -/
theorem comap_slice_map {r d m off len : ℕ} (hm : m ≤ 7 * d + 14)
    (hoff : off + len ≤ m) (x : Data (multiRegs r d)) :
    (List.ofFn fun k : Fin len => (⟨off + k.val, by omega⟩ : Fin m)).map
        (x.comap (scratchEmbed r d m hm)).regs =
      (List.ofFn (scratchSlice r d off len (by omega))).map x.regs := by
  simp [List.map_ofFn, Function.comp_def, scratchEmbed, scratchSlice, Nat.add_assoc]

/-- Reading `scratchSlice` after extending along `scratchEmbed r d m hm` matches the inner slice. -/
theorem extend_slice_map {r d m off len : ℕ} (hm : m ≤ 7 * d + 14)
    (hoff : off + len ≤ m) (y : Data m) (x : Data (multiRegs r d)) :
    (List.ofFn (scratchSlice r d off len (by omega))).map
        (y.extend (scratchEmbed r d m hm) x).regs =
      (List.ofFn fun k : Fin len => (⟨off + k.val, by omega⟩ : Fin m)).map y.regs := by
  simp only [List.map_ofFn, Function.comp_def, Data.extend]
  congr 1 with k
  have heq : scratchSlice r d off len (by omega) k =
      scratchEmbed r d m hm ⟨off + k.val, by omega⟩ :=
    Fin.ext (by simp [Nat.add_assoc])
  rw [heq]
  exact (scratchEmbed_injective r d m hm).extend_apply y.regs x.regs ⟨off + k.val, by omega⟩

private theorem execScratchRegOnly {r d m base S w₁ w₂ L T : ℕ} (hm : m ≤ 7 * d + 14)
    {sub : Code .exact m} (hreg : IsRegOnlyCode sub) {src : Data r} {x : Data (multiRegs r d)}
    {y : Data m} (hrel : MultiRel r d base S w₁ w₂ src x)
    (hex : ExecWithin w₂ sub (x.comap (scratchEmbed r d m hm)) y T) (hym : y.mem = x.mem) :
    ExecBounded w₂ L (sub.rename (scratchEmbed r d m hm)) x (y.extend (scratchEmbed r d m hm) x) T ∧
      MultiRel r d base S w₁ w₂ src (y.extend (scratchEmbed r d m hm) x) := by
  have heb := (ExecBounded.of_execWithin_regOnly (L := L) hreg hex).rename
    (scratchEmbed_injective r d m hm)
  refine ⟨heb, multiRel_frame_ge hrel (heb.bounded hrel.tgt_bounded) (fun j hj => ?_) hym⟩
  exact Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => by fin_index

private theorem copyPairToScratch_exec {r d m base S w₁ w₂ L : ℕ} (hm : m ≤ 7 * d + 14)
    (hin : 4 + d + d ≤ m) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (i j : Fin r) :
    ∃ x₁ x₂, ExecBounded w₂ L (copyToScratch r d i 4 (by omega)) x x₁ (d + 1) ∧
      ExecBounded w₂ L (copyToScratch r d j (4 + d) (by omega)) x₁ x₂ (d + 1) ∧
      MultiRel r d base S w₁ w₂ src x₂ ∧ x₂.mem = x.mem ∧
      Bounded (radix w₂) (x₂.comap (scratchEmbed r d m hm))
        (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩) ∧
      Bounded (radix w₂) (x₂.comap (scratchEmbed r d m hm))
        (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩) ∧
      value (radix w₂) (x₂.comap (scratchEmbed r d m hm))
        (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩) = src.regs i ∧
      value (radix w₂) (x₂.comap (scratchEmbed r d m hm))
        (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩) = src.regs j := by
  obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, hfr₁⟩ :=
    copyToScratch_rel_exec (L := L) (by omega : 4 + d ≤ _) hrel i
  obtain ⟨x₂, h₂, hr₂, hm₂, hmap₂, hfr₂⟩ :=
    copyToScratch_rel_exec (L := L) (by omega : 4 + d + d ≤ _) hr₁ j
  have hcl := (comap_slice_map hm (show 4 + d ≤ m by omega) x₂).trans
    ((List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact hfr₂ _ (.inl (by simp; omega))).trans hmap₁)
  have hcr := (comap_slice_map hm hin x₂).trans
    (hmap₂.trans (List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact hfr₁ _ (.inl (Nat.lt_trans (multiLimb_lt r d j l) (by omega)))))
  exact ⟨x₁, x₂, h₁, h₂, hr₂, hm₂.trans hm₁,
    bounded_of_map_eq hcl (hrel.limbs_bounded i), bounded_of_map_eq hcr (hrel.limbs_bounded j),
    (value_of_map_eq hcl).trans (hrel.reg_eq i), (value_of_map_eq hcr).trans (hrel.reg_eq j)⟩

private def runBinaryLimb {r d m : ℕ} (hm : m ≤ 7 * d + 14) (outOff : ℕ)
    (hout : outOff + d ≤ m) (sub : Code .exact m) (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  .seq (copyToScratch r d i 4 (by omega)) <|
  .seq (copyToScratch r d j (4 + d) (by omega)) <|
  .seq (sub.rename (scratchEmbed r d m hm)) <|
  copyFromScratch r d outOff (by omega) dst

private theorem runBinaryLimb_exec {r d m base S w₁ w₂ L T outOff v : ℕ}
    (hm : m ≤ 7 * d + 14) (hin : 4 + d + d ≤ m) (hout : outOff + d ≤ m)
    {sub : Code .exact m} (hreg : IsRegOnlyCode sub) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x)
    (hv : Fits w₁ v)
    (hspec : ∀ u : Data m,
      Bounded (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩) →
      Bounded (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩) →
      value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩) = src.regs i →
      value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩) = src.regs j →
      ∃ z, ExecWithin w₂ sub u z T ∧
        Bounded (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩) ∧
        value (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩) = v ∧
        z.mem = u.mem) :
    ∃ y, ExecBounded w₂ L (runBinaryLimb hm outOff hout sub dst i j) x y (T + 3 * d + 3) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  obtain ⟨x₁, x₂, h₁, h₂, hr₂, hm₂, hbl, hbr, hvl, hvr⟩ :=
    copyPairToScratch_exec (L := L) hm hin hrel i j
  obtain ⟨z, hz, hzb, hzval, hzm⟩ := hspec (x₂.comap (scratchEmbed r d m hm)) hbl hbr hvl hvr
  obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hm hreg hr₂ hz hzm
  have hext := extend_slice_map hm hout z x₂
  obtain ⟨y, h₄, hr₄, hm₄⟩ := copyFromScratch_exec (L := L) (by omega) hr₃ dst hv
    (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans hzval)
  exact ⟨y, (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by omega), hr₄, hm₄.trans (hzm.trans hm₂)⟩

/-- Evaluate a source comparison condition `cond : Cond r` on the multi-limb layout, placing the
result bit (`1` iff `cond.Holds src`) in `multiCondReg r d` and `1` in `multiOneReg r d`. -/
def compileCondMulti (r d : ℕ) (cond : Cond r) : Code .exact (multiRegs r d) :=
  let (sub, i, j) := match cond with
    | .eq i j => (eqCode d, i, j)
    | .lt i j => (ltCode d, i, j)
  .seq (copyToScratch r d i 4 (by omega)) <|
  .seq (copyToScratch r d j (4 + d) (by omega)) <|
  .seq (sub.rename (scratchEmbed r d (2 * d + 5) (by omega))) <|
  .seq (.op (.copy (multiCondReg r d) (multiScratch r d ⟨4 + 2 * d,
    by dsimp [multiScratchCount]; omega⟩))) <|
  .op (.const (multiOneReg r d) 1)

/-- `compileCondMulti` is memory-free and executes within `6 * d + 5` instructions for `1 ≤ w₂`,
preserving `MultiRel` and `mem`. -/
theorem compileCondMulti_execBounded {r d base S w₁ w₂ L : ℕ} (hw₂ : 1 ≤ w₂)
    (cond : Cond r) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) :
    ∃ y, ExecBounded w₂ L (compileCondMulti r d cond) x y (6 * d + 5) ∧
      MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
      y.regs (multiOneReg r d) = 1 ∧ (y.regs (multiCondReg r d) = 1 ↔ cond.Holds src) := by
  let run (sub : Code .exact (2 * d + 5)) (hreg : IsRegOnlyCode sub) (i j : Fin r) (P : Prop)
      (hspec : ∀ u : Data (2 * d + 5), Bounded (radix w₂) u (cmpLeft d) →
        Bounded (radix w₂) u (cmpRight d) →
        value (radix w₂) u (cmpLeft d) = src.regs i →
        value (radix w₂) u (cmpRight d) = src.regs j →
        ∃ z, ExecWithin w₂ sub u z (4 * d + 1) ∧ (z.regs (cmpOut d) = 1 ↔ P) ∧ z.mem = u.mem) :
      ∃ y, ExecBounded w₂ L
          (.seq (copyToScratch r d i 4 (by omega)) <|
           .seq (copyToScratch r d j (4 + d) (by omega)) <|
           .seq (sub.rename (scratchEmbed r d (2 * d + 5) (by omega))) <|
           .seq (.op (.copy (multiCondReg r d) (multiScratch r d ⟨4 + 2 * d, by wram_omega⟩))) <|
           .op (.const (multiOneReg r d) 1)) x y (6 * d + 5) ∧
        MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
        y.regs (multiOneReg r d) = 1 ∧ (y.regs (multiCondReg r d) = 1 ↔ P) := by
    let hm : 2 * d + 5 ≤ 7 * d + 14 := by omega
    obtain ⟨x₁, x₂, h₁, h₂, hr₂, hm₂, hbl, hbr, hvl, hvr⟩ :=
      copyPairToScratch_exec (L := L) hm (by omega) hrel i j
    obtain ⟨z, hz, hziff, hzm⟩ := hspec _ hbl hbr hvl hvr
    obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hm hreg hr₂ hz hzm
    have hc_eq : (z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).regs
        (multiScratch r d ⟨4 + 2 * d, by wram_omega⟩) = z.regs (cmpOut d) :=
      (scratchEmbed_injective r d (2 * d + 5) hm).extend_apply z.regs x₂.regs (cmpOut d)
    have h4 := copyEq (w := w₂) (L := L) (d := multiCondReg r d) hc_eq
    have h5 : ExecBounded (B := .exact) w₂ L (.op (.const (multiOneReg r d) 1)) _
        (((z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).set (multiCondReg r d)
          (z.regs (cmpOut d))).set (multiOneReg r d) 1) 1 := ExecBounded.const (by fits)
    have hne : multiCondReg r d ≠ multiOneReg r d := by fin_index [multiCondReg, multiOneReg]
    have hr4 : MultiRel r d base S w₁ w₂ src
        ((z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).set
          (multiCondReg r d) (z.regs (cmpOut d))) :=
      multiRel_frame_ge hr₃ (hr₃.tgt_bounded.set
        (hc_eq ▸ hr₃.tgt_bounded.1 (multiScratch r d ⟨4 + 2 * d, by wram_omega⟩)))
        (fun j hj => Function.update_of_ne (by fin_index [multiCondReg]) _ _) rfl
    have hr45 : MultiRel r d base S w₁ w₂ src
        (((z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).set (multiCondReg r d)
          (z.regs (cmpOut d))).set (multiOneReg r d) 1) :=
      multiRel_frame_ge hr4 (hr4.tgt_bounded.set (by fits))
        (fun j hj => Function.update_of_ne (by fin_index [multiOneReg]) _ _) rfl
    exact ⟨_, (h₁.seq (h₂.seq (h₃.seq (h4.seq h5)))).mono (by omega),
      hr45, hzm.trans hm₂, by simp, by simpa [hne] using hziff⟩
  cases cond with
  | eq i j =>
    exact run (eqCode d) (eqCode_isRegOnlyCode d) i j (src.regs i = src.regs j)
      fun u ha hb hva hvb => by
        obtain ⟨z, hz, _, hiff, hm, _⟩ := eqCode_exec hw₂ d u ha hb
        exact ⟨z, hz.mono (by omega), by simpa [hva, hvb] using hiff, hm⟩
  | lt i j =>
    exact run (ltCode d) (ltCode_isRegOnlyCode d) i j (src.regs i < src.regs j)
      fun u ha hb hva hvb => by
        obtain ⟨z, hz, _, hiff, hm, _⟩ := ltCode_exec d u ha hb
        exact ⟨z, hz, by simpa [hva, hvb] using hiff, hm⟩

private def clearLogical (r d : ℕ) (dst : Fin r) : Code .exact (multiRegs r d) :=
  (multiLimbList r d dst).foldr (fun reg acc => .seq (.op (.const reg 0)) acc) .skip

private theorem clearLogical_exec {r d base S w₁ w₂ L : ℕ} {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r) :
    ∃ y, ExecBounded w₂ L (clearLogical r d dst) x y d ∧
      MultiRel r d base S w₁ w₂ (src.set dst 0) y ∧ y.mem = x.mem := by
  have go (l : List (Fin (multiRegs r d))) (hnd : l.Nodup) (x₀ : Data (multiRegs r d)) :
      ∃ y, ExecBounded (B := .exact) w₂ L
          (l.foldr (fun reg acc => Code.seq (.op (.const reg 0)) acc) .skip) x₀ y l.length ∧
        (∀ a ∈ l, y.regs a = 0) ∧ y.mem = x₀.mem ∧ ∀ a ∉ l, y.regs a = x₀.regs a := by
    induction l generalizing x₀ with
    | nil => exact ⟨x₀, ExecBoundedExact.skip.within, by simp, rfl, fun _ _ => rfl⟩
    | cons a l ih =>
      obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨y, hy, hy0, hym, hyf⟩ := ih hnd' (x₀.set a 0)
      exact ⟨y, ((ExecBounded.const (fits_zero w₂)).seq hy).mono (by simp; omega),
        fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ (hyf a hanot).trans (by simp)) (hy0 b),
        hym, fun b hb => (hyf b (List.not_mem_of_not_mem_cons hb)).trans
          (by simp [List.ne_of_not_mem_cons hb])⟩
  obtain ⟨y, hy, hy0, hym, hyf⟩ := go (multiLimbList r d dst)
    (List.nodup_ofFn_ofInjective (multiLimb_injective r d dst)) x
  exact ⟨y, by simpa [clearLogical, List.length_ofFn] using hy,
    multiRel_update_limb hrel dst (fits_zero w₁) (hy.bounded hrel.tgt_bounded) hym
      (fun a ha => hyf a fun hm => by obtain ⟨l, hl⟩ := List.mem_ofFn.mp hm; exact ha l hl)
      (fun a ha => hy0 a ha ▸ Nat.two_pow_pos _) (Multiword.value_eq_zero_of_forall hy0), hym⟩

private def compileDivModMulti (isExact isMod : Bool) {r d : ℕ} (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  let outOff := if isMod then 4 + 3 * d else 4 + 2 * d
  let doDiv := runBinaryLimb (r := r) (d := d) (m := divModRegs d d)
    (by dsimp [divModRegs]; omega) outOff (by dsimp [divModRegs, outOff]; split_ifs <;> omega)
    (divModCode d d) dst i j
  let onZero := if isMod then
      .seq (copyToScratch r d i 4 (by omega)) (copyFromScratch r d 4 (by omega) dst)
    else clearLogical r d dst
  if isExact then doDiv
  else
    .seq (copyToScratch r d j 4 (by omega)) <|
    .seq ((isZeroCode d).rename (scratchEmbed r d (d + 5) (by omega))) <|
    .seq (.op (.const (multiOneReg r d) 1)) <|
    .branch (.eq (multiScratch r d ⟨4 + d,
      by dsimp [multiScratchCount]; omega⟩) (multiOneReg r d)) onZero doDiv

private def compileShiftMulti (isLeft : Bool) {r d : ℕ} (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  let shiftExec := if isLeft then
      (shiftLeftCode d).rename (scratchEmbed r d (2 * d + 6) (by omega))
    else
      (shiftRightCode d).rename (scratchEmbed r d (2 * d + 5) (by omega))
  .seq (copyToScratch r d j 9 (by omega)) <|
  .seq (.op (.copy (multiScratch r d ⟨4,
    by dsimp [multiScratchCount]; omega⟩) (multiWidthReg r d))) <|
  .seq ((assembleSatCode d).rename (scratchEmbed r d (d + 9) (by omega))) <|
  .seq (.op (.copy (multiScratch r d ⟨4 + 2 * d + 6,
    by dsimp [multiScratchCount]; omega⟩) (multiScratch r d ⟨5,
    by dsimp [multiScratchCount]; omega⟩))) <|
  .seq (copyToScratch r d i 4 (by omega)) <|
  .seq (.op (.copy (multiScratch r d ⟨4 + d,
    by dsimp [multiScratchCount]; omega⟩) (multiScratch r d ⟨4 + 2 * d + 6,
    by dsimp [multiScratchCount]; omega⟩))) <|
  .seq shiftExec <|
  copyFromScratch r d (4 + d + 1) (by omega) dst

private def compileBinMulti (isExact : Bool) {r d : ℕ} (f : BinOp) (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  match f with
  | .add => runBinaryLimb (by omega) (4 + 2 * d) (by omega) (addCode d) dst i j
  | .sub => runBinaryLimb (by omega) (4 + 2 * d) (by omega)
      (if isExact then subCode d else truncSubCode d) dst i j
  | .mul => runBinaryLimb (by omega) (4 + 2 * d) (by omega) (mulCode d d) dst i j
  | .div => compileDivModMulti isExact false dst i j
  | .mod => compileDivModMulti isExact true dst i j
  | .and | .or | .xor => runBinaryLimb (by omega) (4 + 2 * d) (by omega) (bitwiseCode f d) dst i j
  | .shiftLeft => compileShiftMulti true dst i j
  | .shiftRight => compileShiftMulti false dst i j

private def compileStandardOpMulti (isExact : Bool) {r d : ℕ} :
    (f : StandardOp) → Fin r → (Fin f.arity → Fin r) → Code .exact (multiRegs r d)
  | .bin f, dst, args => compileBinMulti isExact f dst (args (0 : Fin 2)) (args (1 : Fin 2))
  | .width, dst, _ =>
    .seq (.op (.copy (multiScratch r d ⟨4,
      by dsimp [multiScratchCount]; omega⟩) (multiWidthReg r d))) <|
    .seq ((splitWordCode d).rename (scratchEmbed r d (d + 5) (by omega))) <|
    copyFromScratch r d 5 (by omega) dst

private def setupAddrMulti (r d : ℕ) (a : Fin r) : Code .exact (multiRegs r d) :=
  .seq (copyToScratch r d a 9 (by omega)) <|
  .seq ((assembleLimbsCode d).rename (scratchEmbed r d (d + 9) (by omega))) <|
  .seq (.op (.copy (multiScratch r d ⟨1, by dsimp [multiScratchCount]; omega⟩)
    (multiScratch r d ⟨5, by dsimp [multiScratchCount]; omega⟩))) <|
  .seq (.op (.copy (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩)
    (multiBaseReg r d))) <|
  .op (.copy (multiScratch r d ⟨10, by dsimp [multiScratchCount]; omega⟩) (multiWidthReg r d))

/-- Compile one source data instruction onto the multi-limb layout (`d = 3 * C` digits per logical
register). -/
def compileOpMulti (isExact : Bool) (C : ℕ) {r : ℕ} :
    Op (wordBasis isExact) r → Code .exact (multiRegs r (3 * C)) :=
  let d := 3 * C
  fun
  | .const dst v =>
    .seq ((loadConstCode d v).rename (scratchEmbed r d (d + 5) (by omega))) <|
    copyFromScratch r d 5 (by omega) dst
  | .copy dst s =>
    .seq (copyToScratch r d s 4 (by omega)) (copyFromScratch r d 4 (by omega) dst)
  | .alu f dst args =>
    match isExact, f, args with
    | true, f, args => compileStandardOpMulti true f dst args
    | false, f, args => compileStandardOpMulti false f dst args
  | .load dst a =>
    .seq (setupAddrMulti r d a) <|
    .seq ((readWordLimbsCode d).rename (scratchEmbed r d (14 + d) (by omega))) <|
    copyFromScratch r d 14 (by omega) dst
  | .store a s =>
    .seq (setupAddrMulti r d a) <|
    .seq (copyToScratch r d s 14 (by omega)) <|
    (writeWordLimbsCode d).rename (scratchEmbed r d (14 + d) (by omega))

private theorem copyWidthScratch_exec {r d base S w₁ w₂ L : ℕ} {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) :
    let s4 := multiScratch r d ⟨4, by wram_omega⟩
    let u := x.set s4 w₁
    ExecBounded (B := .exact) w₂ L (.op (.copy s4 (multiWidthReg r d))) x u 1 ∧
      MultiRel r d base S w₁ w₂ src u ∧ Fits w₂ w₁ := by
  have hw := hrel.width_eq ▸ hrel.tgt_bounded.1 (multiWidthReg r d)
  exact ⟨copyEq (w := w₂) (L := L) hrel.width_eq, multiRel_set_scratch hrel ⟨4, by wram_omega⟩ hw,
    hw⟩

private theorem finishScratchLimbs_exec {r d base S w₁ w₂ L m outOff T v : ℕ}
    (hm : m ≤ 7 * d + 14) (hout : outOff + d ≤ m) {sub : Code .exact m} (hreg : IsRegOnlyCode sub)
    (dst : Fin r) {src : Data r} {u : Data (multiRegs r d)} {z : Data m}
    (hru : MultiRel r d base S w₁ w₂ src u) (hv : Fits w₁ v)
    (hz : ExecWithin w₂ sub (u.comap (scratchEmbed r d m hm)) z T)
    (hzb : Bounded (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩))
    (hzval : value (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩) = v)
    (hzm : z.mem = u.mem) :
    ∃ y, ExecBounded w₂ L (.seq (sub.rename (scratchEmbed r d m hm))
        (copyFromScratch r d outOff (by omega) dst)) u y (T + (d + 1)) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = u.mem := by
  obtain ⟨h₁, hr₁⟩ := execScratchRegOnly (L := L) hm hreg hru hz hzm
  have hext := extend_slice_map hm hout z u
  obtain ⟨y, h₂, hr₂, hm₂⟩ := copyFromScratch_exec (L := L) (by omega) hr₁ dst hv
    (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans hzval)
  exact ⟨y, h₁.seq h₂, hr₂, hm₂.trans hzm⟩

private theorem compileShiftMulti_execBounded {r d base S w₁ w₂ L : ℕ}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (isLeft : Bool) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) {v : ℕ}
    (hev : (if isLeft then src.regs i <<< src.regs j else src.regs i >>> src.regs j) = v)
    (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ L (compileShiftMulti isLeft dst i j) x y (20 * d + 34) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  have hcap2 := two_pow_le_radix_pow hcap
  obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, _⟩ :=
    copyToScratch_rel_exec (L := L) (by omega : 9 + d ≤ _) hrel j
  obtain ⟨h₂, hr₂, hw₁fit⟩ := copyWidthScratch_exec (L := L) hr₁
  set x₂ := x₁.set (multiScratch r d ⟨4, by wram_omega⟩) w₁
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  have hmapA := (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) x₂).trans
    ((List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact Function.update_of_ne (by fin_index [scratchSlice, multiScratch]) _ _).trans hmap₁)
  obtain ⟨za, hza, _, _, hza_out, hzam, _⟩ := assembleSatCode_exec hw₂
    (x₂.comap (scratchEmbed r d _ hmA)) (by simpa [scratchEmbed, x₂, multiScratch] using hw₁fit)
    (bounded_of_map_eq hmapA (hrel.limbs_bounded j))
  obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hmA (assembleSatCode_isRegOnlyCode d) hr₂ hza hzam
  set s := min (src.regs j) w₁
  have hs_eq : (za.extend (scratchEmbed r d _ hmA) x₂).regs
      (multiScratch r d ⟨5, by wram_omega⟩) = s :=
    ((scratchEmbed_injective r d _ hmA).extend_apply za.regs x₂.regs (assembleOut d)).trans <| by
      rw [hza_out,
        show value (radix w₂) (x₂.comap (scratchEmbed r d _ hmA)) (assembleIn d) = src.regs j from
          (value_of_map_eq hmapA).trans (hrel.reg_eq j)]
      simp [x₂, assembleLim, scratchEmbed, multiScratch, s]
  let saveSlot := multiScratch r d ⟨4 + 2 * d + 6, by wram_omega⟩
  let x₄ := (za.extend (scratchEmbed r d _ hmA) x₂).set saveSlot s
  have hsfit : Fits w₂ s := hw₁fit.of_le (Nat.min_le_right _ _)
  have h₄ := copyEq (w := w₂) (L := L) (d := saveSlot) hs_eq
  have hr₄ := multiRel_set_scratch hr₃ ⟨4 + 2 * d + 6, by wram_omega⟩ hsfit
  obtain ⟨x₅, h₅, hr₅, hm₅, hmap₅, hfr₅⟩ :=
    copyToScratch_rel_exec (L := L) (by omega : 4 + d ≤ _) hr₄ i
  have hx₅s : x₅.regs saveSlot = s :=
    (hfr₅ saveSlot (.inr (by dsimp [saveSlot]; omega))).trans (Function.update_self _ _ _)
  let x₆ := x₅.set (multiScratch r d ⟨4 + d, by wram_omega⟩) s
  have h₆ := copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨4 + d, by wram_omega⟩) hx₅s
  have hr₆ := multiRel_set_scratch hr₅ ⟨4 + d, by wram_omega⟩ hsfit
  have hpm : x₆.mem = x.mem := hm₅.trans (hzam.trans hm₁)
  have hmapI (m : ℕ) (hm : m ≤ 7 * d + 14) (hi : 4 + d ≤ m) :
      (List.ofFn fun k : Fin d => (⟨4 + k.val, by omega⟩ : Fin m)).map
        (x₆.comap (scratchEmbed r d m hm)).regs = (multiLimbList r d i).map x₄.regs :=
    (comap_slice_map hm hi x₆).trans ((List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact Function.update_of_ne (by fin_index [scratchSlice, multiScratch]) _ _).trans hmap₅)
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hev
    let hmR : 2 * d + 5 ≤ 7 * d + 14 := by omega
    have hmi := hmapI _ hmR (by omega)
    obtain ⟨zs, hzs, hzsb, hzsval, hzsm, _⟩ := shiftRightCode_exec hw₂ d
      (x₆.comap (scratchEmbed r d _ hmR)) (bounded_of_map_eq hmi (hr₄.limbs_bounded i))
      (by simpa [scratchEmbed, x₆, multiScratch] using hsfit)
    have hsh_eq : src.regs i >>> s = v := by
      rw [← hev]
      simp only [s, Nat.shiftRight_eq_div_pow]
      rcases le_or_gt (src.regs j) w₁ with hle | hgt
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right hgt.le, Nat.div_eq_of_lt (hrel.src_regs_lt i),
          Nat.div_eq_of_lt ((hrel.src_regs_lt i).trans (Nat.pow_lt_pow_right Nat.one_lt_two hgt))]
    obtain ⟨y, hy, hry, hym⟩ := finishScratchLimbs_exec (L := L) hmR (by omega)
      (shiftRightCode_isRegOnlyCode d) dst hr₆ hv hzs hzsb (hzsval.trans <| by
        rw [show value (radix w₂) (x₆.comap (scratchEmbed r d _ hmR)) (shrIn d) = src.regs i from
              (value_of_map_eq hmi).trans (hr₄.reg_eq i),
          show (x₆.comap (scratchEmbed r d _ hmR)).regs (shrAmt d) = s by simp [x₆, shrAmt]]
        exact hsh_eq) hzsm
    exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| h₄.seq <| h₅.seq <| h₆.seq hy).mono (by omega),
      hry, hym.trans hpm⟩
  · simp only [↓reduceIte] at hev
    let hmL : 2 * d + 6 ≤ 7 * d + 14 := by omega
    have hmi := hmapI _ hmL (by omega)
    obtain ⟨zs, hzs, hzsb, _, hzo, hzsval, hzsm, _⟩ := shiftLeftCode_exec hw₂ d
      (x₆.comap (scratchEmbed r d _ hmL)) (bounded_of_map_eq hmi (hr₄.limbs_bounded i))
      (by simpa [scratchEmbed, x₆, multiScratch] using hsfit)
    have hsh_eq : src.regs i <<< s = v := by
      rw [← hev]
      simp only [s, Nat.shiftLeft_eq]
      rcases Nat.eq_zero_or_pos (src.regs i) with hi0 | hipos
      · simp [hi0]
      · have hle : 2 ^ src.regs j ≤ v :=
          hev ▸ Nat.shiftLeft_eq _ _ ▸ Nat.le_mul_of_pos_left _ hipos
        rw [Nat.min_eq_left (hv.lt_of_pow_le hle).le]
    have hvi : value (radix w₂) (x₆.comap (scratchEmbed r d _ hmL)) (shlIn d) = src.regs i :=
      (value_of_map_eq hmi).trans (hr₄.reg_eq i)
    have hnoov := hzo.mpr (by
      simpa [hvi, x₆, scratchEmbed, multiScratch, hsh_eq] using lt_of_lt_of_le hv hcap2)
    obtain ⟨y, hy, hry, hym⟩ := finishScratchLimbs_exec (L := L) hmL (by omega)
      (shiftLeftCode_isRegOnlyCode d) dst hr₆ hv hzs hzsb ((hzsval hnoov).trans <| by
        have ha : (x₆.comap (scratchEmbed r d _ hmL)).regs (shlAmt d) = s := by simp [x₆, shlAmt]
        rw [hvi, ha, hsh_eq]) hzsm
    exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| h₄.seq <| h₅.seq <| h₆.seq hy).mono (by nlinarith),
      hry, hym.trans hpm⟩

private theorem divModSteps_ge (d : ℕ) :
    d * (5 * d + 2) + d + 5 ≤ divModSteps d d + 16 * d + 26 := by
  dsimp only [divModSteps]
  nlinarith

private theorem compileDivModMulti_execBounded {r d base S w₁ w₂ L : ℕ}
    (hw₂ : 2 ≤ w₂) (isExact isMod : Bool) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) {v : ℕ}
    (hev : evalWordBin isExact (if isMod then .mod else .div) (src.regs i) (src.regs j) = some v)
    (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ L (compileDivModMulti isExact isMod dst i j) x y
        (divModSteps d d + 7 * d + 9) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  let outOff := if isMod then 4 + 3 * d else 4 + 2 * d
  have hdiv {z : Data (multiRegs r d)} (hrz : MultiRel r d base S w₁ w₂ src z)
      (hpos : 0 < src.regs j)
      (hveq : (if isMod then src.regs i % src.regs j else src.regs i / src.regs j) = v) :
      ∃ y, ExecBounded w₂ L (runBinaryLimb (by dsimp [divModRegs]; omega) outOff
          (by dsimp [divModRegs, outOff]; split_ifs <;> omega) (divModCode d d) dst i j)
          z y (divModSteps d d + 3 * d + 3) ∧
        MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = z.mem := by
    refine runBinaryLimb_exec (by dsimp [divModRegs]; omega) (by dsimp [divModRegs]; omega)
      (by dsimp [divModRegs, outOff]; split_ifs <;> omega) (divModCode_isRegOnlyCode d d)
      dst i j hrz hv fun u ha hb hva hvb => ?_
    obtain ⟨q, hq, hqb, hrb, hqv, hrv, hqm, _⟩ := divModCode_exec hw₂ d d u ha hb (hvb ▸ hpos)
    let outRegs : List (Fin (divModRegs d d)) :=
      List.ofFn fun k : Fin d =>
        ⟨outOff + k.val, by dsimp [divModRegs, outOff]; split_ifs <;> omega⟩
    have hpick (regs : List (Fin (divModRegs d d))) (w : ℕ) (hr : regs = outRegs)
        (hb' : Bounded (radix w₂) q regs) (hv' : value (radix w₂) q regs = w) (he : w = v) :
        ∃ q', ExecWithin w₂ (divModCode d d) u q' (divModSteps d d) ∧
          Bounded (radix w₂) q' outRegs ∧ value (radix w₂) q' outRegs = v ∧ q'.mem = u.mem :=
      ⟨q, hq, hr ▸ hb', hr ▸ hv'.trans he, hqm⟩
    cases isMod
    · exact hpick (divModQuot d d) _
        (by apply List.ext_getElem <;> simp [outRegs, divModQuot, registers, outOff]; omega)
        hqb hqv (by rw [show value (radix w₂) u (divModDividend d d) = src.regs i from hva,
          show value (radix w₂) u (divModDivisor d d) = src.regs j from hvb]; simpa using hveq)
    · exact hpick (divModRem d d) _
        (by apply List.ext_getElem <;> simp [outRegs, divModRem, registers, outOff]; omega)
        hrb hrv (by rw [show value (radix w₂) u (divModDividend d d) = src.regs i from hva,
          show value (radix w₂) u (divModDivisor d d) = src.regs j from hvb]; simpa using hveq)
  cases isExact
  · simp only [evalWordBin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
    obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, _⟩ :=
      copyToScratch_rel_exec (L := L) (by omega : 4 + d ≤ _) hrel j
    let hmZ : d + 5 ≤ 7 * d + 14 := by omega
    have hmz := (comap_slice_map hmZ (show 4 + d ≤ d + 5 by omega) x₁).trans hmap₁
    obtain ⟨zz, hzz, _, hziff, hzzm, _⟩ := isZeroCode_exec (Nat.le_of_succ_le hw₂) d
      (x₁.comap (scratchEmbed r d _ hmZ))
    obtain ⟨h₂, hr₂⟩ := execScratchRegOnly (L := L) hmZ (isZeroCode_isRegOnlyCode d) hr₁ hzz hzzm
    let x₃ := (zz.extend (scratchEmbed r d _ hmZ) x₁).set (multiOneReg r d) 1
    have h₃ : ExecBounded (B := .exact) w₂ L (.op (.const (multiOneReg r d) 1)) _ x₃ 1 :=
      ExecBounded.const (by fits)
    have hr₃ : MultiRel r d base S w₁ w₂ src x₃ :=
      multiRel_frame_ge hr₂ (hr₂.tgt_bounded.set (by fits))
        (fun j hj => Function.update_of_ne (by fin_index [multiOneReg]) _ _) rfl
    have hflag : x₃.regs (multiScratch r d ⟨4 + d, by wram_omega⟩) = 1 ↔ src.regs j = 0 := by
      have he := (scratchEmbed_injective r d _ hmZ).extend_apply zz.regs x₁.regs (isZeroOut d)
      have hne : multiScratch r d ⟨4 + d, by wram_omega⟩ ≠ multiOneReg r d := by
        fin_index [multiScratch, multiOneReg]
      rw [show x₃.regs _ = zz.regs (isZeroOut d) from (Function.update_of_ne hne _ _).trans he,
        hziff, show isZeroIn d = List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩ from rfl,
        (value_of_map_eq hmz).trans (hrel.reg_eq j)]
    have hx3_1 : x₃.regs (multiOneReg r d) = 1 := by simp [x₃]
    by_cases hj0 : src.regs j = 0
    · have hcond : Cond.Holds (.eq (multiScratch r d ⟨4 + d, by wram_omega⟩) (multiOneReg r d))
          x₃ := by simp [Cond.Holds, hx3_1, hflag.mpr hj0]
      cases isMod
      · obtain ⟨y, hy, hry, hym⟩ := clearLogical_exec (L := L) hr₃ dst
        exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| .branch_pos hcond hy).mono (by omega),
          (by simpa [hj0] using hev.symm : v = 0) ▸ hry, hym.trans (hzzm.trans hm₁)⟩
      · obtain ⟨u, hu, hru, hmu, hmapu, _⟩ :=
          copyToScratch_rel_exec (L := L) (by omega : 4 + d ≤ _) hr₃ i
        obtain ⟨y, hy, hry, hym⟩ := copyFromScratch_exec (L := L) (by omega : 4 + d ≤ _) hru dst hv
          (bounded_of_map_eq hmapu (hr₃.limbs_bounded i))
          (((value_of_map_eq hmapu).trans (hr₃.reg_eq i)).trans (by simpa [hj0] using hev))
        exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| .branch_pos hcond (hu.seq hy)).mono (by omega),
          hry, hym.trans (hmu.trans (hzzm.trans hm₁))⟩
    · have hcond : ¬Cond.Holds (.eq (multiScratch r d ⟨4 + d, by wram_omega⟩) (multiOneReg r d))
          x₃ := by simp [Cond.Holds, hx3_1, mt hflag.mp hj0]
      obtain ⟨y, hy, hry, hym⟩ :=
        hdiv hr₃ (Nat.pos_of_ne_zero hj0) (by cases isMod <;> simpa using hev)
      exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| .branch_neg hcond hy).mono (by omega),
        hry, hym.trans (hzzm.trans hm₁)⟩
  · cases isMod <;>
    · simp only [evalWordBin, ↓reduceIte, Bool.false_eq_true, BinOp.evalExact,
        Option.ite_none_left_eq_some, Option.some.injEq] at hev
      obtain ⟨y, hy, hry, hym⟩ := hdiv hrel (Nat.pos_of_ne_zero hev.1) (by simpa using hev.2)
      exact ⟨y, hy.mono (by omega), hry, hym⟩

private theorem compileBinMulti_execBounded {r d base S w₁ w₂ L : ℕ}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (isExact : Bool) (f : BinOp) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) {v : ℕ}
    (hev : evalWordBin isExact f (src.regs i) (src.regs j) = some v) (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ L (compileBinMulti isExact f dst i j) x y (divModSteps d d + 19 * d + 29) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  have hcap2 := two_pow_le_radix_pow hcap
  have hdm := divModSteps_ge d
  let B := divModSteps d d + 19 * d + 29
  have hB {c : Code .exact _} {T P y} (h : T ≤ B) (t : ExecBounded w₂ L c x y T ∧ P) :
      ExecBounded w₂ L c x y B ∧ P := ⟨t.1.mono h, t.2⟩
  let sl {m} o (h : o + d ≤ m) := List.ofFn fun k : Fin d => (⟨o + k.val, by omega⟩ : Fin m)
  have hbin {m T} (hm : m ≤ 7 * d + 14) (hin : 4 + d + d ≤ m) (hout : 4 + 2 * d + d ≤ m) sub
      (hreg : IsRegOnlyCode sub)
      (hspec : ∀ u : Data m, Bounded (radix w₂) u (sl 4 (by omega)) →
        Bounded (radix w₂) u (sl (4 + d) (by omega)) →
        value (radix w₂) u (sl 4 (by omega)) = src.regs i →
        value (radix w₂) u (sl (4 + d) (by omega)) = src.regs j →
        ∃ z, ExecWithin w₂ sub u z T ∧ Bounded (radix w₂) z (sl (4 + 2 * d) hout) ∧
          value (radix w₂) z (sl (4 + 2 * d) hout) = v ∧ z.mem = u.mem)
      (hT : T + (3 * d + 3) ≤ B) :=
    (runBinaryLimb_exec (L := L) (outOff := 4 + 2 * d) hm hin hout hreg dst i j hrel hv hspec).imp
      fun _ => hB hT
  cases f with
  | add =>
    have hv' : src.regs i + src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
    exact hbin (by omega) (by omega) (by omega) _ (addCode_isRegOnlyCode d)
      (fun u ha hb hva hvb => by
        obtain ⟨z, hz, hzb, _, heq, hzm, _⟩ := addCode_exec hw₂ d u ha hb
        change value (radix w₂) z (List.ofFn _) + _ * radix w₂ ^ d =
          value (radix w₂) u (List.ofFn _) + value (radix w₂) u (List.ofFn _) at heq
        rw [hva, hvb, hv'] at heq
        have hc0 := eq_zero_of_add_mul_lt (heq.symm ▸ lt_of_lt_of_le hv hcap2)
        rw [hc0, zero_mul, add_zero] at heq
        exact ⟨z, hz, hzb, heq, hzm⟩) (by dsimp only [B, divModSteps] at hdm ⊢; nlinarith)
  | sub =>
    cases isExact
    · have hv' : src.regs i - src.regs j = v := by simpa [evalWordBin] using hev
      exact hbin (by omega) (by omega) (by omega) _ (truncSubCode_isRegOnlyCode d)
        (fun u ha hb hva hvb => by
          obtain ⟨z, hz, hzb, _, _, heq, hzm, _⟩ := truncSubCode_exec hw₂ d u ha hb
          exact ⟨z, hz, hzb, heq.trans (by
            rw [show value (radix w₂) u (binFlagLeft d) = _ from hva,
              show value (radix w₂) u (binFlagRight d) = _ from hvb, hv']), hzm⟩)
        (by dsimp only [B, divModSteps] at hdm ⊢; nlinarith)
    · simp only [evalWordBin, ↓reduceIte, BinOp.evalExact, Option.ite_none_right_eq_some,
        Option.some.injEq] at hev
      exact hbin (by omega) (by omega) (by omega) _ (subCode_isRegOnlyCode d)
        (fun u ha hb hva hvb => by
          obtain ⟨z, hz, hzb, _, hiff, heq, hzm, _⟩ := subCode_exec hw₂ d u ha hb
          have hbit : z.regs (binFlagBit d) = 0 := hiff.mpr <| by
            rw [show value (radix w₂) u (binFlagRight d) = _ from hvb,
              show value (radix w₂) u (binFlagLeft d) = _ from hva]
            exact hev.1
          change value (radix w₂) z (sl (4 + 2 * d) (by omega)) +
            value (radix w₂) u (sl (4 + d) (by omega)) =
            value (radix w₂) u (sl 4 (by omega)) + _ at heq
          rw [hva, hvb, hbit, zero_mul, add_zero] at heq
          exact ⟨z, hz, hzb, by omega, hzm⟩)
        (by dsimp only [B, divModSteps] at hdm ⊢; nlinarith)
  | mul =>
    exact hbin (by omega) (by omega) (by omega) _ (mulCode_isRegOnlyCode d d)
      (fun u ha hb hva hvb => by
        have hv' : src.regs i * src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
        obtain ⟨z, hz, hzb, heq, hzm, _⟩ := mulCode_exec hw₂ d d u ha hb
        have htake : (outputRegs d d).take d = sl (4 + 2 * d) (by omega) :=
          List.ext_getElem (by simp [sl, outputRegs, registers]) fun k hk _ => by
            simp [sl, outputRegs, registers]
            omega
        have hsplit := htake ▸ (List.take_append_drop d (outputRegs d d)).symm
        change value (radix w₂) z (outputRegs d d) =
          value (radix w₂) u (List.ofFn _) * value (radix w₂) u (List.ofFn _) at heq
        rw [hsplit, value, List.map_append, Nat.ofDigits_append, List.length_map, List.length_ofFn,
          hva, hvb, hv'] at heq
        have hhi0 := eq_zero_of_add_mul_lt
          ((Nat.mul_comm (radix w₂ ^ d) _ ▸ heq).symm ▸ lt_of_lt_of_le hv hcap2)
        rw [hhi0, mul_zero, add_zero] at heq
        exact ⟨z, hz, fun k hk => hzb k (hsplit ▸ List.mem_append_left _ hk), heq, hzm⟩)
      (by dsimp only [B]; omega)
  | div | mod =>
    let f' m h := (compileDivModMulti_execBounded (L := L) hw₂ isExact m dst i j hrel h hv).imp
      fun _ => hB (by dsimp only [B]; omega)
    first | exact f' false hev | exact f' true hev
  | and | or | xor =>
    have hbit op (hsup : Multiword.Bitwise.Supported op)
        (hev' : evalWordBin isExact op (src.regs i) (src.regs j) = some v) :=
      hbin (by omega) (by omega) (by omega) (bitwiseCode op d) (bitwiseCode_isRegOnlyCode op d)
        (fun u ha hb hva hvb => by
          obtain ⟨z, hz, hzb, heq, hzm, _⟩ := bitwiseCode_exec hsup d u ha hb
          have hv' : op.eval (src.regs i) (src.regs j) = v := by
            rcases hsup with rfl | rfl | rfl <;> cases isExact <;>
              simpa [evalWordBin, BinOp.eval] using hev'
          exact ⟨z, hz, hzb, heq.trans (by rw [show value (radix w₂) u (bitwiseLeft d) = _ from hva,
            show value (radix w₂) u (bitwiseRight d) = _ from hvb, hv']), hzm⟩)
        (by dsimp only [B, divModSteps] at hdm ⊢; nlinarith)
    first | exact hbit .and (.inl rfl) hev | exact hbit .or (.inr (.inl rfl)) hev
          | exact hbit .xor (.inr (.inr rfl)) hev
  | shiftLeft | shiftRight =>
    first
      | exact (compileShiftMulti_execBounded hw₂ hcap true dst i j hrel
          (by cases isExact <;> simpa [evalWordBin] using hev) hv).imp
          fun _ => hB (by dsimp only [B, divModSteps] at hdm ⊢; nlinarith)
      | exact (compileShiftMulti_execBounded hw₂ hcap false dst i j hrel
          (by cases isExact <;> simpa [evalWordBin] using hev) hv).imp
          fun _ => hB (by dsimp only [B, divModSteps] at hdm ⊢; nlinarith)

private theorem setupAddrMulti_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (a : Fin r) {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (hidx : src.regs a < S) :
    let L := base + packedWords S w₁ w₂
    ∃ u, ExecBounded w₂ L (setupAddrMulti r d a) x u (10 * d + 19) ∧
      MultiRel r d base S w₁ w₂ src u ∧ u.mem = x.mem ∧
      u.regs (multiScratch r d ⟨0, by wram_omega⟩) = base ∧
      u.regs (multiScratch r d ⟨1, by wram_omega⟩) = src.regs a ∧
      u.regs (multiScratch r d ⟨10, by wram_omega⟩) = w₁ := by
  let L := base + packedWords S w₁ w₂
  obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, _⟩ :=
    copyToScratch_rel_exec (L := L) (by omega : 9 + d ≤ _) hrel a
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  have hma := (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) x₁).trans hmap₁
  obtain ⟨z, hz, _, _, hzout, hzm, _⟩ := assembleLimbsCode_exec hw₂
    (x₁.comap (scratchEmbed r d _ hmA)) (bounded_of_map_eq hma (hrel.limbs_bounded a))
  obtain ⟨h₂, hr₂⟩ := execScratchRegOnly (L := L) hmA (assembleLimbsCode_isRegOnlyCode d) hr₁ hz hzm
  have ha_fit : Fits w₂ (src.regs a) := fits_idx_of_packed (by omega) (hrel.src_regs_lt a) hidx hfit
  have ha_le : src.regs a ≤ 2 ^ w₂ - 1 := Nat.le_sub_one_of_lt ha_fit
  have hval : (z.extend (scratchEmbed r d _ hmA) x₁).regs
      (multiScratch r d ⟨5, by wram_omega⟩) = src.regs a := by
    have h := (scratchEmbed_injective r d _ hmA).extend_apply z.regs x₁.regs (assembleOut d)
    have hv : value (radix w₂) (x₁.comap (scratchEmbed r d _ hmA)) (assembleIn d) = src.regs a :=
      (value_of_map_eq hma).trans (hrel.reg_eq a)
    exact h.trans (by rw [hzout, hv, Nat.min_eq_left ha_le])
  let hr3a := multiRel_set_scratch hr₂ ⟨1, by wram_omega⟩ ha_fit
  let hr3b := multiRel_set_scratch hr3a ⟨0, by wram_omega⟩
    (hr3a.base_eq ▸ hr3a.tgt_bounded.1 (multiBaseReg r d))
  let hr3c := multiRel_set_scratch hr3b ⟨10, by wram_omega⟩
    (hr3b.width_eq ▸ hr3b.tgt_bounded.1 (multiWidthReg r d))
  have h₃ := (copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨1, by wram_omega⟩) hval).seq <|
    (copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨0, by wram_omega⟩) hr3a.base_eq).seq <|
    copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨10, by wram_omega⟩) hr3b.width_eq
  exact ⟨_, (h₁.seq (h₂.seq h₃)).mono (by omega), hr3c, hzm.trans hm₁,
    by simp [multiScratch, Fin.ext_iff], by simp [multiScratch, Fin.ext_iff], by simp⟩

/-- Every frontier-bounded source data instruction over `wordBasis isExact` is simulated by
`compileOpMulti` under the tight frontier `base + packedWords S w₁ w₂` whenever `2 ≤ w₂` and
`w₁ ≤ C * w₂`, preserving all memory strictly below `base`. -/
theorem compileOpMulti_execBounded {isExact : Bool} {C r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {o : Op (wordBasis isExact) r} (hbits : maxConstBits (.op o) ≤ maxBits)
    {src src' : Data r} {tgt : Data (multiRegs r (3 * C))}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src tgt) (hb : o.BoundedAccess S src)
    (he : o.eval w₁ src = some src') :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpMulti isExact C o) tgt y
        (multiStepFactor C maxBits) ∧
      MultiRel r (3 * C) base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let d := 3 * C
  let L := base + packedWords S w₁ w₂
  have hcap : w₁ ≤ d * (w₂ / 2) := width_le_three_mul_half hw₂ hC
  have hcap2 := two_pow_le_radix_pow hcap
  have hdm := divModSteps_ge d
  cases o with
  | const dst v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    let hm : d + 5 ≤ 7 * d + 14 := by omega
    obtain ⟨z, hz, hzb, hzval, hzm⟩ := loadConstCode_exec hw₂ d v (lt_of_lt_of_le hv hcap2)
      (tgt.comap (scratchEmbed r d _ hm))
    obtain ⟨y, hy, hry, hym⟩ := finishScratchLimbs_exec (L := L) hm (by omega)
      (loadConstCode_isRegOnlyCode d v) dst hrel hv hz hzb hzval hzm
    simp only [maxConstBits] at hbits
    exact ⟨y, hy.mono (by dsimp only [multiStepFactor, d] at *; nlinarith), hry,
      fun addr _ => congrFun hym addr⟩
  | copy dst s =>
    cases he
    obtain ⟨u, hu, hru, hmu, hmap, _⟩ :=
      copyToScratch_rel_exec (L := L) (by omega : 4 + d ≤ _) hrel s
    obtain ⟨y, hy, hry, hym⟩ := copyFromScratch_exec (L := L) (by omega) hru dst
      (hrel.src_regs_lt s) (bounded_of_map_eq hmap (hrel.limbs_bounded s))
      ((value_of_map_eq hmap).trans (hrel.reg_eq s))
    exact ⟨y, (hu.seq hy).mono (by wram_omega), hry, fun addr _ => congrFun (hym.trans hmu) addr⟩
  | alu f dst args =>
    obtain ⟨v, hv_int, hv, rfl⟩ := Op.eval_alu_eq_some.mp he
    cases isExact <;> cases f with
    | width =>
      cases hv_int
      obtain ⟨h₁, hru, hw₁fit⟩ := copyWidthScratch_exec (L := L) hrel
      set u := tgt.set (multiScratch r d ⟨4, by wram_omega⟩) w₁
      let hm : d + 5 ≤ 7 * d + 14 := by omega
      obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d
        (u.comap (scratchEmbed r d _ hm)) (by simpa [scratchEmbed, u, multiScratch] using hw₁fit)
      have hmod_w := Nat.mod_eq_of_lt (lt_of_lt_of_le (fits_self w₁) hcap2)
      change value (radix w₂) z (List.ofFn fun k : Fin d => ⟨5 + k.val, _⟩) = _ at hzval
      obtain ⟨y, hy, hry, hym⟩ := finishScratchLimbs_exec (L := L) hm (by omega)
        (splitWordCode_isRegOnlyCode d) dst hru hv hz hzb
        (by simpa [scratchEmbed, u, multiScratch, hmod_w] using hzval) hzm
      exact ⟨y, (h₁.seq hy).mono (by dsimp only [multiStepFactor, d] at *; nlinarith), hry,
        fun addr _ => congrFun hym addr⟩
    | bin f =>
      first
      | exact (compileBinMulti_execBounded (L := L) hw₂ hcap false f dst (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hy, hr, hm⟩ =>
            ⟨hy.mono (by dsimp only [d]; wram_omega), hr, fun addr _ => congrFun hm addr⟩
      | exact (compileBinMulti_execBounded (L := L) hw₂ hcap true f dst (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hy, hr, hm⟩ =>
            ⟨hy.mono (by dsimp only [d]; wram_omega), hr, fun addr _ => congrFun hm addr⟩
  | load dst a =>
    cases he
    obtain ⟨u, hu, hru, hmu, hu0, hu1, hu10⟩ := setupAddrMulti_exec hw₂ hfit a hrel hb
    let hm : 14 + d ≤ 7 * d + 14 := by omega
    obtain ⟨z, hz, hzm, _, _, _, hzb, hzval⟩ := readWordLimbsCode_execBounded (d := d)
      (x := u.comap (scratchEmbed r d _ hm)) hw₂ hcap hb hfit (hru.tgt_bounded.comap _) hu0 hu1 hu10
    have h₂ := hz.rename (scratchEmbed_injective r d _ hm)
    have hr₂ := multiRel_frame_ge hru (h₂.bounded hru.tgt_bounded)
      (fun k hk => Function.extend_apply' _ _ _ fun ⟨_, hl⟩ => by fin_index [d]) hzm
    have hext := extend_slice_map hm (show 14 + d ≤ 14 + d by omega) z u
    obtain ⟨y, h₃, hr₃, hm₃⟩ := copyFromScratch_exec (L := L) (by omega) hr₂ dst
      (hrel.packed.read_eq _ hb ▸ readWord_lt base w₁ w₂ tgt.mem (src.regs a))
      (bounded_of_map_eq hext hzb)
      ((value_of_map_eq hext).trans (hzval.trans (by simpa [hmu] using hrel.packed.read_eq _ hb)))
    exact ⟨y, (hu.seq (h₂.seq h₃)).mono (by dsimp only [multiStepFactor, d] at *; nlinarith), hr₃,
      fun addr _ => congrFun (hm₃.trans (hzm.trans hmu)) addr⟩
  | store a s =>
    cases he
    obtain ⟨u, hu, hru, hmu, hu0, hu1, hu10⟩ := setupAddrMulti_exec hw₂ hfit a hrel hb
    obtain ⟨v, hv, hrv, hmv, hmap, hfrv⟩ :=
      copyToScratch_rel_exec (L := L) (by omega : 14 + d ≤ _) hru s
    let hm : 14 + d ≤ 7 * d + 14 := by omega
    have hms := (comap_slice_map hm (show 14 + d ≤ 14 + d by omega) v).trans hmap
    obtain ⟨z, hz, hzm, _⟩ := writeWordLimbsCode_execBounded (d := d)
      (x := v.comap (scratchEmbed r d _ hm)) hw₂ hcap hb hfit (hrv.tgt_bounded.comap _)
      (bounded_of_map_eq hms (hru.limbs_bounded s))
      ((hfrv _ (.inl (by simp))).trans hu0) ((hfrv _ (.inl (by simp))).trans hu1)
      ((hfrv _ (.inl (by simp))).trans hu10)
    have h₂ := hz.rename (scratchEmbed_injective r d _ hm)
    have hwm : z.mem = writeWord base w₁ w₂ tgt.mem (src.regs a) (src.regs s) := by
      rw [hzm, Data.comap_mem, hmv, hmu,
        show limbRegs d = List.ofFn fun k : Fin d => ⟨14 + k.val, by omega⟩ from rfl,
        (value_of_map_eq hms).trans (hru.reg_eq s)]
    have hfr := multiRel_frame_ge hrv (y := ⟨(z.extend (scratchEmbed r d _ hm) v).regs, v.mem⟩)
      ⟨(h₂.bounded hrv.tgt_bounded).1, hrv.tgt_bounded.2⟩
      (fun k hk => Function.extend_apply' _ _ _ fun ⟨_, hl⟩ => by fin_index [d]) rfl
    exact ⟨_, (hu.seq (hv.seq h₂)).mono (by dsimp only [multiStepFactor, d] at *; nlinarith),
      { hfr with
        tgt_bounded := h₂.bounded hrv.tgt_bounded
        packed := hwm ▸ hrel.packed.write (by omega) hb (hrel.src_regs_lt s) },
      fun addr ha => hwm ▸ writeWord_outside (by omega) tgt.mem hb (src.regs s) (.inl ha)⟩

/-- Compile a structured program onto the multi-limb layout (`3 * C` digits per source register)
using caller-supplied `compileRand` for `Code.rand` nodes (reused by randomized word-size
simulation). -/
def compileCodeMultiWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) :
    Code (wordBasis isExact) r → Code .exact (multiRegs r (3 * C))
  | .skip => .skip
  | .op o => compileOpMulti isExact C o
  | .rand d s => compileRand d s
  | .seq c₁ c₂ =>
    .seq (compileCodeMultiWithRand isExact C compileRand c₁)
      (compileCodeMultiWithRand isExact C compileRand c₂)
  | .branch t p q =>
    .seq (compileCondMulti r (3 * C) t)
      (.branch (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
        (compileCodeMultiWithRand isExact C compileRand p)
        (compileCodeMultiWithRand isExact C compileRand q))
  | .loop t body =>
    .seq (compileCondMulti r (3 * C) t)
      (.loop (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
        (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r (3 * C) t)))
  | .loopUntil t body =>
    .seq (compileCondMulti r (3 * C) t)
      (.loopUntil (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
        (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r (3 * C) t)))

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.skip`. -/
@[simp] theorem compileCodeMultiWithRand_skip (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) :
    compileCodeMultiWithRand isExact C f .skip = .skip := by
  unfold compileCodeMultiWithRand; rfl

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.op`. -/
@[simp] theorem compileCodeMultiWithRand_op (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (o : Op (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.op o) = compileOpMulti isExact C o := by
  unfold compileCodeMultiWithRand; rfl

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.rand`. -/
@[simp] theorem compileCodeMultiWithRand_rand (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (d s : Fin r) :
    compileCodeMultiWithRand isExact C f (.rand d s) = f d s := by
  unfold compileCodeMultiWithRand; rfl

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.seq`. -/
@[simp] theorem compileCodeMultiWithRand_seq (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (c₁ c₂ : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.seq c₁ c₂) =
      .seq (compileCodeMultiWithRand isExact C f c₁)
        (compileCodeMultiWithRand isExact C f c₂) := by
  rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.branch`. -/
@[simp] theorem compileCodeMultiWithRand_branch (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (t : Cond r)
    (p q : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.branch t p q) =
      .seq (compileCondMulti r (3 * C) t)
        (.branch (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
          (compileCodeMultiWithRand isExact C f p)
          (compileCodeMultiWithRand isExact C f q)) := by
  rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.loop`. -/
@[simp] theorem compileCodeMultiWithRand_loop (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.loop t body) =
      .seq (compileCondMulti r (3 * C) t)
        (.loop (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
          (.seq (compileCodeMultiWithRand isExact C f body) (compileCondMulti r (3 * C) t))) := by
  rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileCodeMultiWithRand_loopUntil (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.loopUntil t body) =
      .seq (compileCondMulti r (3 * C) t)
        (.loopUntil (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
          (.seq (compileCodeMultiWithRand isExact C f body) (compileCondMulti r (3 * C) t))) := by
  rw [compileCodeMultiWithRand]

/-- Deterministic specialization of `compileCodeMultiWithRand`, emitting a faulting target `rand`
placeholder on `Code.rand`. -/
def compileCodeMulti (isExact : Bool) (C : ℕ) {r : ℕ} :
    Code (wordBasis isExact) r → Code .exact (multiRegs r (3 * C)) :=
  compileCodeMultiWithRand isExact C fun _ _ =>
    .rand ⟨0, by dsimp [multiRegs, multiScratchCount]; omega⟩ ⟨0,
    by dsimp [multiRegs, multiScratchCount]; omega⟩

private abbrev mkLoop {B : Basis} {r : ℕ} (isUntil : Bool) : Cond r → Code B r → Code B r :=
  if isUntil then .loopUntil else .loop

private theorem compileCodeMulti_exec_aux {isExact : Bool} {C r base S w₁ w₂ maxBits n : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    {src src' : Data r} (h : ExecBoundedExact w₁ S c src src' n) :
    let K := multiStepFactor C maxBits
    let L := base + packedWords S w₁ w₂
    let d := 3 * C
    let cc := compileCodeMultiWithRand isExact C compileRand
    (∀ tgt, MultiRel r d base S w₁ w₂ src tgt →
      ∃ y, ExecBounded w₂ L (cc c) tgt y (K * n) ∧
        MultiRel r d base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr) ∧
    (∀ (isUntil : Bool) t body, c = mkLoop isUntil t body → ∀ tgt,
      MultiRel r d base S w₁ w₂ src tgt →
      tgt.regs (multiOneReg r d) = 1 → (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds src) →
      ∃ y m, m + (6 * d + 5) ≤ K * n ∧
        ExecBoundedExact w₂ L (mkLoop isUntil (.eq (multiCondReg r d) (multiOneReg r d))
          (.seq (cc body) (compileCondMulti r d t))) tgt y m ∧
        MultiRel r d base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr) := by
  let K := multiStepFactor C maxBits
  let L := base + packedWords S w₁ w₂
  let d := 3 * C
  let cc := compileCodeMultiWithRand isExact C compileRand
  let flag : Cond (multiRegs r d) := .eq (multiCondReg r d) (multiOneReg r d)
  let loopOf isU t body := mkLoop isU flag (.seq (cc body) (compileCondMulti r d t))
  let postOf (b : Data r) (tgt y : Data (multiRegs r d)) : Prop :=
    MultiRel r d base S w₁ w₂ b y ∧ ∀ addr < base, y.mem addr = tgt.mem addr
  let loopSpec isU t body a b steps : Prop :=
    ∀ tgt, MultiRel r d base S w₁ w₂ a tgt → tgt.regs (multiOneReg r d) = 1 →
      (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
      ∃ y m, m + (6 * d + 5) ≤ K * steps ∧ ExecBoundedExact w₂ L (loopOf isU t body) tgt y m ∧
        postOf b tgt y
  have hw1 : 1 ≤ w₂ := by omega
  have hKc : 6 * d + 7 ≤ K := by
    have := divModSteps_ge d
    dsimp only [K, multiStepFactor, d] at *
    nlinarith
  have hwrap isU t body {a b : Data r} {steps : ℕ} (hinner : loopSpec isU t body a b steps) :
      (∀ tgt, MultiRel r d base S w₁ w₂ a tgt →
        ∃ y, ExecBounded w₂ L (cc (mkLoop isU t body)) tgt y (K * steps) ∧ postOf b tgt y) ∧
      (∀ isU' t' body', mkLoop isU t body = mkLoop isU' t' body' →
        loopSpec isU' t' body' a b steps) := by
    refine ⟨fun tgt hr => ?_, fun isU' t' body' heq => by
      cases isU <;> cases isU' <;> cases heq <;> exact hinner⟩
    obtain ⟨u, hu, hru, hmu, h1, hiff⟩ := compileCondMulti_execBounded (L := L) hw1 t hr
    obtain ⟨y, m, hm, he, hry, hmy⟩ := hinner u hru h1 hiff
    have hcode : cc (mkLoop isU t body) = .seq (compileCondMulti r d t) (loopOf isU t body) := by
      cases isU <;> rfl
    exact ⟨y, hcode ▸ (hu.seq ⟨m, le_rfl, he⟩).mono (by omega), hry,
      fun addr ha => (hmy addr ha).trans (congrFun hmu addr)⟩
  have hiter isU t body {a b z : Data r} {n₀ m₀ : ℕ}
      (ihb : ∀ tgt, MultiRel r d base S w₁ w₂ a tgt →
        ∃ u, ExecBounded w₂ L (cc body) tgt u (K * n₀) ∧ postOf b tgt u)
      (ihl : loopSpec isU t body b z m₀)
      (hstep : ∀ {tgt v y : Data (multiRegs r d)} {s₁ s₂ : ℕ},
        tgt.regs (multiOneReg r d) = 1 → (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
        ExecBoundedExact w₂ L (.seq (cc body) (compileCondMulti r d t)) tgt v s₁ →
        ExecBoundedExact w₂ L (loopOf isU t body) v y s₂ →
        ExecBoundedExact w₂ L (loopOf isU t body) tgt y (s₁ + s₂ + 2)) :=
    hwrap isU t body (steps := n₀ + m₀ + 2) fun tgt hr h1 hiff => by
      obtain ⟨u, ⟨s₀, hs₀, he₀⟩, hru, hmu⟩ := ihb tgt hr
      obtain ⟨v, ⟨s₁, hs₁, he₁⟩, hrv, hmv, hv1, hviff⟩ :=
        compileCondMulti_execBounded (L := L) hw1 t hru
      obtain ⟨y, s₂, hs₂, he₂, hry, hmy⟩ := ihl v hrv hv1 hviff
      exact ⟨y, s₀ + s₁ + s₂ + 2, by dsimp only [K, d] at *; linarith,
        hstep h1 hiff (he₀.seq he₁) he₂, hry,
        fun addr ha => (hmy addr ha).trans (hmv ▸ hmu addr ha)⟩
  induction h with
  | skip =>
    exact ⟨fun tgt hr => ⟨tgt, ExecBoundedExact.skip.within, hr, fun _ _ => rfl⟩,
      fun b _ _ h => by cases b <;> cases h⟩
  | op hb ho =>
    exact ⟨fun tgt hr => by simpa [Nat.mul_one] using
      compileOpMulti_execBounded hw₂ hC hfit hbits hr hb ho,
      fun b _ _ h => by cases b <;> cases h⟩
  | seq _ _ ih₁ ih₂ =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, fun b _ _ h => by cases b <;> cases h⟩
    obtain ⟨u, hu, hru, hmu⟩ := (ih₁ hbits.1).1 tgt hr
    obtain ⟨y, hy, hry, hmy⟩ := (ih₂ hbits.2).1 u hru
    exact ⟨y, (hu.seq hy).mono (by nlinarith), hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩
  | branch_pos ht _ ih =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, fun b _ _ h => by cases b <;> cases h⟩
    obtain ⟨u, hu, hru, hmu, h1, hiff⟩ := compileCondMulti_execBounded (L := L) hw1 _ hr
    obtain ⟨y, hy, hry, hmy⟩ := (ih hbits.1).1 u hru
    exact ⟨y, (hu.seq (.branch_pos (by simp [h1, hiff.mpr ht]) hy)).mono
        (by dsimp only [K, d] at hKc ⊢; nlinarith),
      hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩
  | branch_neg ht _ ih =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, fun b _ _ h => by cases b <;> cases h⟩
    obtain ⟨u, hu, hru, hmu, h1, hiff⟩ := compileCondMulti_execBounded (L := L) hw1 _ hr
    obtain ⟨y, hy, hry, hmy⟩ := (ih hbits.2).1 u hru
    exact ⟨y, (hu.seq (.branch_neg (by simp [h1, mt hiff.mp ht]) hy)).mono
        (by dsimp only [K, d] at hKc ⊢; nlinarith),
      hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩
  | @loop_exit t body a ht =>
    exact hwrap false t body fun tgt hr h1 hiff =>
      ⟨tgt, 2, by omega, .loop_exit (by simp [flag, h1, mt hiff.mp ht]), hr, fun _ _ => rfl⟩
  | @loop_iter t body _ _ _ _ _ ht _ _ ihb ihl =>
    exact hiter false t body (ihb hbits).1 ((ihl hbits).2 false _ _ rfl)
      fun h1 hiff => .loop_iter (by simp [flag, h1, hiff.mpr ht])
  | @loopUntil_exit t body a ht =>
    exact hwrap true t body fun tgt hr h1 hiff =>
      ⟨tgt, 1, by omega, .loopUntil_exit (by simp [flag, h1, hiff.mpr ht]), hr, fun _ _ => rfl⟩
  | @loopUntil_iter t body _ _ _ _ _ ht _ _ ihb ihl =>
    exact hiter true t body (ihb hbits).1 ((ihl hbits).2 true _ _ rfl)
      fun h1 hiff => .loopUntil_iter (by simp [flag, h1, mt hiff.mp ht])

/-- Frontier-bounded simulation of `compileCodeMultiWithRand` for `2 ≤ w₂` and `w₁ ≤ C * w₂` (valid
for any `compileRand` hook, since `ExecBoundedExact` never executes `Code.rand`). -/
theorem compileCodeMultiWithRand_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (multiRegs r (3 * C))}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact C compileRand c) tgt y
        (multiStepFactor C (maxConstBits c) * n) ∧
      MultiRel r (3 * C) base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  (compileCodeMulti_exec_aux compileRand hw₂ hC hfit le_rfl h).1 tgt hrel

/-- Frontier-bounded simulation of deterministic `compileCodeMulti` for `2 ≤ w₂` and
`w₁ ≤ C * w₂`. -/
theorem compileCodeMulti_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (multiRegs r (3 * C))}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCodeMulti isExact C c) tgt y
        (multiStepFactor C (maxConstBits c) * n) ∧
      MultiRel r (3 * C) base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileCodeMultiWithRand_execBounded _ hw₂ hC hfit hrel h

/-! ## Section 5: Runtime-dispatched bidirectional compiler -/

/-- Physical register count of the runtime-dispatched bidirectional compiler: the multi-limb file
plus `r` dedicated single-word lanes for the `w₁ ≤ w₂` fast path. -/
abbrev bidirRegs (r C : ℕ) : ℕ := multiRegs r (3 * C) + r

/-- Injective embedding of the single-register layout into `bidirRegs r C`, sharing `base`, `w₁`,
and the first `10` scratch slots while placing logical registers in the upper `r` lanes. -/
@[expose] def bidirSingleMap (r C : ℕ) (k : Fin (singleRegs r)) : Fin (bidirRegs r C) :=
  if h1 : k.val < r then Fin.natAdd (multiRegs r (3 * C)) ⟨k.val, h1⟩
  else if k.val = r then Fin.castAdd r (multiBaseReg r (3 * C))
  else if k.val = r + 1 then Fin.castAdd r (multiWidthReg r (3 * C))
  else Fin.castAdd r (multiScratch r (3 * C)
    ⟨k.val - (r + 2), by
      have := k.isLt; dsimp only [singleRegs, multiScratchCount] at this ⊢; omega⟩)

/-- `bidirSingleMap r C` is injective. -/
theorem bidirSingleMap_injective (r C : ℕ) : Function.Injective (bidirSingleMap r C) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold bidirSingleMap at hv
  have ha := a.isLt; have hb := b.isLt; dsimp only [singleRegs] at ha hb
  split_ifs at hv <;> simp only [Fin.val_natAdd, Fin.val_castAdd, multiBaseReg, multiWidthReg,
    multiScratch, multiRegs, multiScratchCount] at hv <;> exact Fin.ext (by omega)

private theorem copyEqW {r w : ℕ} {d s : Fin r} {x : Data r} {v : ℕ} (h : x.regs s = v) :
    ExecWithin (B := .exact) w (.op (.copy d s)) x (x.set d v) 1 := by
  subst h; exact ExecWithin.copy

private def unpackOneReg (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq ((copyToScratch r d i 9 (by omega)).rename (Fin.castAdd r)) <|
  .seq ((assembleLimbsCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 9) (by omega))) <|
  .op (.copy (Fin.natAdd (multiRegs r d) i) (Fin.castAdd r (multiScratch r d ⟨5,
    by dsimp [multiScratchCount]; omega⟩)))

private def unpackPrefixRegs (r d : ℕ) : (k : ℕ) → k ≤ r → Code .exact (multiRegs r d + r)
  | 0, _ => .skip
  | k + 1, hk => .seq (unpackPrefixRegs r d k (by omega)) (unpackOneReg r d ⟨k, hk⟩)

/-- Assemble all `r` multi-limb logical registers (`multiLimbList r d i`) into the upper `r`
single-word lanes (`Fin.natAdd (multiRegs r d) i`). -/
def unpackAllRegsCode (r d : ℕ) : Code .exact (multiRegs r d + r) :=
  unpackPrefixRegs r d r le_rfl

/-- Renaming registers preserves `IsRegOnlyCode`. -/
theorem isRegOnlyCode_rename {m n : ℕ} (f : Fin m → Fin n) (c : Code .exact m)
    (h : IsRegOnlyCode c) : IsRegOnlyCode (c.rename f) := by
  induction c with
  | op o => cases o <;> exact h
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | skip => trivial
  | loop _ _ ih | loopUntil _ _ ih => exact ih h
  | rand => exact h

/-- `unpackAllRegsCode` uses only register instructions. -/
theorem unpackAllRegsCode_isRegOnlyCode (r d : ℕ) : IsRegOnlyCode (unpackAllRegsCode r d) := by
  have go (k : ℕ) (hk : k ≤ r) : IsRegOnlyCode (unpackPrefixRegs r d k hk) := by
    induction k with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih _, isRegOnlyCode_rename _ _ (copyBank_isRegOnlyCode _ _ _),
        isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d), trivial⟩
  exact go r le_rfl

/-- When `w₁ ≤ w₂` and `2 ≤ w₂`, `unpackAllRegsCode r (3 * C)` populates a valid `SingleRel` view
along `bidirSingleMap r C` in `r * (10 * (3 * C) + 17)` instructions without touching memory. -/
theorem unpackAllRegsCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂)
    {src : Data r} {x : Data (bidirRegs r C)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackAllRegsCode r (3 * C)) x y (r * (10 * (3 * C) + 17)) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      SingleRel r base S w₁ w₂ src (y.comap (bidirSingleMap r C)) := by
  let d := 3 * C
  have go (k : ℕ) (hk : k ≤ r) :
      ∃ y, ExecWithin w₂ (unpackPrefixRegs r d k hk) x y (k * (10 * d + 17)) ∧
        y.Bounded w₂ ∧ y.mem = x.mem ∧
        MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
        ∀ j : Fin r, j.val < k → y.regs (Fin.natAdd (multiRegs r d) j) = src.regs j := by
    induction k with
    | zero =>
      exact ⟨x, (Cslib.Program.ExecWithin.skip (T := 0)).mono (by omega), hxb, rfl, hrel,
        fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hub, hum, hru, huj⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      obtain ⟨v₁, hv₁, hrv₁, hmv₁, hmap₁, _⟩ :=
        copyToScratch_rel_exec (L := 0) (by omega : 9 + d ≤ _) hru i
      let u₁ := v₁.extend (Fin.castAdd r) u
      have hu₁ := hv₁.toExecWithin.rename (Fin.castAdd_injective _ _)
      let hmA : d + 9 ≤ 7 * d + 14 := by omega
      have hma : (assembleIn d).map (v₁.comap (scratchEmbed r d _ hmA)).regs =
          (multiLimbList r d i).map (u.comap (Fin.castAdd r)).regs :=
        (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) v₁).trans hmap₁
      obtain ⟨z, hz, _, _, hzout, hzm, _⟩ := assembleLimbsCode_exec hw₂
        (v₁.comap (scratchEmbed r d _ hmA)) (bounded_of_map_eq hma (hru.limbs_bounded i))
      have hcomp : u₁.comap (Fin.castAdd r ∘ scratchEmbed r d _ hmA) =
          v₁.comap (scratchEmbed r d _ hmA) :=
        Data.ext (funext fun _ => (Fin.castAdd_injective _ r).extend_apply v₁.regs u.regs _) rfl
      let fA := Fin.castAdd r ∘ scratchEmbed r d _ hmA
      have hfA : Function.Injective fA :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      let u₂ := z.extend fA u₁
      have hu₂ := (hcomp ▸ hz).rename hfA
      have hsrc_fit : Fits w₂ (src.regs i) := (hrel.src_regs_lt i).mono hle
      have hsrc_le : src.regs i ≤ 2 ^ w₂ - 1 := Nat.le_sub_one_of_lt hsrc_fit
      have hu₂_5 : u₂.regs (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)) = src.regs i := by
        simpa [u₂, Data.extend, fA, scratchEmbed, multiScratch, hzout,
          (value_of_map_eq hma).trans (hru.reg_eq i), Nat.min_eq_left hsrc_le] using
          hfA.extend_apply z.regs u₁.regs (assembleOut d)
      let y := u₂.set (Fin.natAdd (multiRegs r d) i) (src.regs i)
      have hall : ExecWithin w₂ (unpackPrefixRegs r d (k + 1) hk) x y ((k + 1) * (10 * d + 17)) :=
        (hu.seq (hu₁.seq (hu₂.seq (copyEqW hu₂_5)))).mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
      have hlow : ∀ l : Fin (multiRegs r d), l.val < r * d + 2 →
          y.regs (Fin.castAdd r l) = v₁.regs l := fun l hl => by
        have hne_li : Fin.castAdd r l ≠ Fin.natAdd (multiRegs r d) i := by fin_index
        simp only [y, u₂, u₁, Data.set_regs, Function.update_of_ne hne_li, Data.extend]
        rw [Function.extend_apply' _ _ _ (fun ⟨m, hm⟩ => by fin_index [fA, Function.comp_apply]),
          (Fin.castAdd_injective _ _).extend_apply]
      refine ⟨y, hall, hall.bounded hxb, hzm.trans (hmv₁.trans hum),
        multiRel_frame_ge hrv₁ ((hall.bounded hxb).comap _) hlow hzm, fun j hj => ?_⟩
      by_cases hjk : j = i
      · subst hjk
        simp [y]
      · have hne : Fin.natAdd (multiRegs r d) j ≠ Fin.natAdd (multiRegs r d) i := by fin_index
        simp only [y, u₂, u₁, Data.set_regs, Function.update_of_ne hne, Data.extend]
        rw [Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by
              fin_index [fA, Function.comp_apply, scratchEmbed, multiRegs, multiScratchCount]),
          Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by fin_index)]
        exact huj j (by fin_index [i])
  obtain ⟨y, hy, hyb, hym, hry, hyj⟩ := go r le_rfl
  exact ⟨y, hy, hyb, hym, ⟨⟨fun k => hyb.1 _, hyb.2⟩, hrel.src_regs_lt,
    by simpa [bidirSingleMap, singleBaseReg] using hry.base_eq,
    by simpa [bidirSingleMap, singleWidthReg] using hry.width_eq,
    fun i => by simpa [bidirSingleMap, singleReg, i.isLt] using hyj i i.isLt, hry.packed⟩⟩

private def packOneReg (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (.op (.copy (Fin.castAdd r (multiScratch r d ⟨4,
    by dsimp [multiScratchCount]; omega⟩)) (Fin.natAdd (multiRegs r d) i))) <|
  .seq ((splitWordCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 5) (by omega))) <|
  (copyFromScratch r d 5 (by omega) i).rename (Fin.castAdd r)

private def packPrefixRegs (r d : ℕ) : (k : ℕ) → k ≤ r → Code .exact (multiRegs r d + r)
  | 0, _ => .skip
  | k + 1, hk => .seq (packPrefixRegs r d k (by omega)) (packOneReg r d ⟨k, hk⟩)

/-- Split the upper `r` single-word lanes (`Fin.natAdd (multiRegs r d) i`) back into the `r`
multi-limb logical registers (`multiLimbList r d i`). -/
def packAllRegsCode (r d : ℕ) : Code .exact (multiRegs r d + r) :=
  packPrefixRegs r d r le_rfl

/-- `packAllRegsCode` uses only register instructions. -/
theorem packAllRegsCode_isRegOnlyCode (r d : ℕ) : IsRegOnlyCode (packAllRegsCode r d) := by
  have go (k : ℕ) (hk : k ≤ r) : IsRegOnlyCode (packPrefixRegs r d k hk) := by
    induction k with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih _, trivial, isRegOnlyCode_rename _ _ (splitWordCode_isRegOnlyCode d),
        isRegOnlyCode_rename _ _ (copyBank_isRegOnlyCode _ _ _)⟩
  exact go r le_rfl

/-- When `2 ≤ w₂` and `w₁ ≤ C * w₂`, `packAllRegsCode r (3 * C)` writes a valid `MultiRel` view
along `Fin.castAdd r` from a `SingleRel` view along `bidirSingleMap r C` in
`r * (3 * (3 * C) + 8)` instructions without touching memory. -/
theorem packAllRegsCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {src : Data r} {x : Data (bidirRegs r C)} (hxb : x.Bounded w₂)
    (hrel : SingleRel r base S w₁ w₂ src (x.comap (bidirSingleMap r C))) :
    ∃ y, ExecWithin w₂ (packAllRegsCode r (3 * C)) x y (r * (3 * (3 * C) + 8)) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      MultiRel r (3 * C) base S w₁ w₂ src (y.comap (Fin.castAdd r)) := by
  let d := 3 * C
  have hcap2 := two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)
  have go (k : ℕ) (hk : k ≤ r) :
      ∃ y, ExecWithin w₂ (packPrefixRegs r d k hk) x y (k * (3 * d + 8)) ∧
        y.Bounded w₂ ∧ y.mem = x.mem ∧
        y.regs (Fin.castAdd r (multiBaseReg r d)) = base ∧
        y.regs (Fin.castAdd r (multiWidthReg r d)) = w₁ ∧
        (∀ j : Fin r, y.regs (Fin.natAdd (multiRegs r d) j) = src.regs j) ∧
        (∀ j : Fin r, j.val < k →
          Bounded (radix w₂) (y.comap (Fin.castAdd r)) (multiLimbList r d j) ∧
          value (radix w₂) (y.comap (Fin.castAdd r)) (multiLimbList r d j) = src.regs j) := by
    induction k with
    | zero =>
      exact ⟨x, (Cslib.Program.ExecWithin.skip (T := 0)).mono (by omega), hxb, rfl,
        by simpa [bidirSingleMap, singleBaseReg] using hrel.base_eq,
        by simpa [bidirSingleMap, singleWidthReg] using hrel.width_eq,
        fun j => by simpa [bidirSingleMap, singleReg, j.isLt] using hrel.reg_eq j,
        fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hub, hum, hubase, huw, hulane, hulimb⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      let u₁ := u.set (Fin.castAdd r (multiScratch r d ⟨4, by wram_omega⟩)) (src.regs i)
      let hmS : d + 5 ≤ 7 * d + 14 := by omega
      let fS := Fin.castAdd r ∘ scratchEmbed r d _ hmS
      have hfS : Function.Injective fS :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d (u₁.comap fS)
        (by simpa [fS, scratchEmbed, u₁, multiScratch] using hulane i ▸ hub.1 (Fin.natAdd _ i))
      let u₂ := z.extend fS u₁
      obtain ⟨v, hv, hvm, hvout, hvfr⟩ := copyBank_exec (scratchSlice r d 5 d (by omega))
        (multiLimb r d i) (multiScratch r d ⟨0, by wram_omega⟩) (multiLimb_injective r d i)
        (fun a b he => by have := multiLimb_lt r d i b; fin_index)
        w₂ (u₂.comap (Fin.castAdd r))
      let y := v.extend (Fin.castAdd r) u₂
      have hall : ExecWithin w₂ (packPrefixRegs r d (k + 1) hk) x y ((k + 1) * (3 * d + 8)) :=
        (hu.seq ((copyEqW (hulane i)).seq ((hz.rename hfS).seq
          (hv.rename (Fin.castAdd_injective _ _))))).mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
      have hcast := (Fin.castAdd_injective (multiRegs r d) r).extend_apply v.regs u₂.regs
      have hpres (a : Fin (multiRegs r d)) (ha : a.val < r * d + 2)
          (hnd : ∀ l, multiLimb r d i l ≠ a) :
          y.regs (Fin.castAdd r a) = u.regs (Fin.castAdd r a) := by
        change Function.extend (Fin.castAdd r) v.regs u₂.regs (Fin.castAdd r a) = _
        rw [hcast, hvfr a hnd]
        change Function.extend fS z.regs u₁.regs (Fin.castAdd r a) = _
        rw [Function.extend_apply' _ _ _ (fun ⟨m, h⟩ => by fin_index [fS, Function.comp_apply])]
        exact Function.update_of_ne (by fin_index [multiScratch]) _ _
      have hmap_i : (multiLimbList r d i).map (y.comap (Fin.castAdd r)).regs =
          (splitWordOut d).map z.regs := by
        apply List.ext_getElem
        · simp only [List.length_map, multiLimbList, splitWordOut, registers, List.length_ofFn]
        · intro m hm₁ _
          have hm : m < d := by simpa [multiLimbList] using hm₁
          simp only [splitWordOut, multiLimbList, registers, List.getElem_map, List.getElem_ofFn,
            Data.comap_regs, y, Data.extend]
          rw [hcast, hvout]
          exact (congrArg (Function.extend fS z.regs u₁.regs) (Fin.ext (by
            dsimp only [fS, Function.comp_apply, Fin.val_castAdd]; omega))).trans
            (hfS.extend_apply z.regs u₁.regs ⟨4 + 1 + m, by omega⟩)
      have hmod := Nat.mod_eq_of_lt (lt_of_lt_of_le (hrel.src_regs_lt i) hcap2)
      refine ⟨y, hall, hall.bounded hxb, hvm.trans (hzm.trans hum),
        (hpres _ (by simp) fun l hl => by have := multiLimb_lt r d i l; fin_index).trans hubase,
        (hpres _ (by simp) fun l hl => by have := multiLimb_lt r d i l; fin_index).trans huw,
        fun j => by
          simp only [y, u₂, u₁, Data.extend]
          rw [Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by fin_index),
            Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by
              fin_index [fS, Function.comp_apply, scratchEmbed, multiRegs, multiScratchCount])]
          exact (Function.update_of_ne
            (by fin_index [multiRegs, multiScratch, multiScratchCount]) _ _).trans (hulane j),
        fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        have hv_i := (value_of_map_eq hmap_i).trans hzval
        simp only [fS, u₁, Data.comap_regs, Function.comp_apply, splitWordIn, Data.set_regs,
          Function.update_self] at hv_i
        exact ⟨bounded_of_map_eq hmap_i hzb, by rwa [hmod] at hv_i⟩
      · have hjeq : ∀ a ∈ multiLimbList r d j,
            (y.comap (Fin.castAdd r)).regs a = (u.comap (Fin.castAdd r)).regs a := fun a ha => by
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
          exact hpres _ (Nat.lt_trans (multiLimb_lt r d j l) (by omega))
            (fun m => multiLimb_ne_of_ne r d (Ne.symm hji) m l)
        obtain ⟨hbj, hvj⟩ := hulimb j (by fin_index [i])
        exact ⟨fun a ha => hjeq a ha ▸ hbj a ha, (value_congr hjeq).trans hvj⟩
  obtain ⟨y, hy, hyb, hym, hbase, hw, _, hlimbs⟩ := go r le_rfl
  exact ⟨y, hy, hyb, hym, ⟨⟨fun k => hyb.1 _, hyb.2⟩, hrel.src_regs_lt, hbase, hw,
    fun i => (hlimbs i i.isLt).1, fun i => (hlimbs i i.isLt).2, hym ▸ hrel.packed⟩⟩

/-- Runtime-dispatched bidirectional compiler accepting caller-supplied `Code.rand` handlers for
the growing (`randSingle`) and shrinking (`randMulti`) branches. -/
def compileCodeWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  .seq (.op (.exactWidth (Fin.castAdd r (multiScratch r (3 * C) ⟨0,
    by dsimp [multiScratchCount]; omega⟩)))) <|
  .branch (.lt (Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩))
      (Fin.castAdd r (multiWidthReg r (3 * C))))
    ((compileCodeMultiWithRand isExact C randMulti c).rename (Fin.castAdd r))
    (.seq (unpackAllRegsCode r (3 * C)) <|
      .seq ((compileCodeSingleWithRand isExact randSingle c).rename (bidirSingleMap r C)) <|
      packAllRegsCode r (3 * C))

/-- Unfolding equation exposing the runtime dispatch body of `compileCodeWithRand` for plain-import
module clients. -/
theorem compileCodeWithRand_def (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (c : Code (wordBasis isExact) r) :
    compileCodeWithRand isExact C randSingle randMulti c =
      .seq (.op (.exactWidth (Fin.castAdd r (multiScratch r (3 * C) ⟨0,
        by dsimp [multiScratchCount]; omega⟩))))
        (.branch (.lt (Fin.castAdd r (multiScratch r (3 * C) ⟨0,
            by dsimp [multiScratchCount]; omega⟩))
          (Fin.castAdd r (multiWidthReg r (3 * C))))
        ((compileCodeMultiWithRand isExact C randMulti c).rename (Fin.castAdd r))
        (.seq (unpackAllRegsCode r (3 * C))
          (.seq ((compileCodeSingleWithRand isExact randSingle c).rename (bidirSingleMap r C))
            (packAllRegsCode r (3 * C))))) := by
  unfold compileCodeWithRand
  rfl

/-- Deterministic runtime-dispatched bidirectional compiler reading `w₂` via `Op.exactWidth` and
dispatching `w₁ ≤ w₂` to the single-register path and `w₂ < w₁` to the multi-limb path. -/
def compileCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  compileCodeWithRand isExact C
    (fun d s => .rand (singleReg r d) (singleReg r s))
    (fun _ _ =>
      .rand ⟨0, by dsimp [multiRegs, multiScratchCount]; omega⟩ ⟨0,
      by dsimp [multiRegs, multiScratchCount]; omega⟩) c

/-- Frontier-bounded simulation of `compileCodeWithRand` across both `w₁ ≤ w₂` (single-register
dilation `singleStepFactor = 57` plus one-time register conversion `r * (39 * C + 25) + 3`) and
`w₂ < w₁ ≤ C * w₂` (multi-limb dilation `multiStepFactor C (maxConstBits c)` plus `2`). -/
theorem compileCodeWithRand_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeWithRand isExact C randSingle randMulti c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S w₁ w₂
  let wSlot := Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)
  let t₁ := tgt.set wSlot w₂
  have h1 : ExecBounded (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 :=
    ExecBounded.alu rfl (fits_self w₂)
  have ht₁b : t₁.Bounded w₂ := h1.bounded htb
  have hrel₁ : MultiRel r (3 * C) base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) :=
    multiRel_frame_ge hrel ⟨fun k => ht₁b.1 _, ht₁b.2⟩
      (fun k hk => Function.update_of_ne (fun h => by
        have : k.val = r * (3 * C) + 4 := congrArg Fin.val h; omega) _ _) rfl
  have hw_eq : t₁.regs (Fin.castAdd r (multiWidthReg r (3 * C))) = w₁ := hrel₁.width_eq
  have ht1_w : t₁.regs wSlot = w₂ := by simp [t₁]
  by_cases hle : w₁ ≤ w₂
  · obtain ⟨u, hu, hub, hum, hru⟩ := unpackAllRegsCode_exec hw₂ hle ht₁b hrel₁
    obtain ⟨v, hv, hrv, hmv⟩ :=
      compileCodeSingleWithRand_execBounded randSingle (by omega) hle hfit hru h
    let u₁ := v.extend (bidirSingleMap r C) u
    have hu₁ := hv.rename (bidirSingleMap_injective r C)
    have hru₁ : SingleRel r base S w₁ w₂ src' (u₁.comap (bidirSingleMap r C)) := by
      simpa [u₁, Data.comap_extend (bidirSingleMap_injective r C)] using hrv
    obtain ⟨y, hy, hyb, hym, hry⟩ := packAllRegsCode_exec hw₂ hC (hu₁.bounded hub) hru₁
    have hcond : ¬Cond.Holds (.lt wSlot (Fin.castAdd r (multiWidthReg r (3 * C)))) t₁ := by
      change ¬(t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r (3 * C))))
      rw [ht1_w, hw_eq]; omega
    refine ⟨y, ?_, hyb, hry,
      fun addr ha => (congrFun hym addr).trans ((hmv addr ha).trans (congrFun hum addr))⟩
    rw [ite_eq_left hle]; unfold compileCodeWithRand
    exact (h1.seq (ExecBounded.branch_neg hcond
      ((ExecBounded.of_execWithin_regOnly (unpackAllRegsCode_isRegOnlyCode _ _) hu).seq
        (hu₁.seq (ExecBounded.of_execWithin_regOnly (packAllRegsCode_isRegOnlyCode _ _) hy))))).mono
      (by dsimp only [singleStepFactor]; ring_nf; omega)
  · have hlt : w₂ < w₁ := by omega
    obtain ⟨v, hv, hrv, hmv⟩ := compileCodeMultiWithRand_execBounded randMulti hw₂ hC hfit hrel₁ h
    have hv' := hv.rename (Fin.castAdd_injective (multiRegs r (3 * C)) r)
    have hcond : Cond.Holds (.lt wSlot (Fin.castAdd r (multiWidthReg r (3 * C)))) t₁ := by
      change t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r (3 * C)))
      rw [ht1_w, hw_eq]; exact hlt
    refine ⟨v.extend (Fin.castAdd r) t₁, ?_, hv'.bounded ht₁b,
      by simpa [Data.comap_extend (Fin.castAdd_injective _ _)] using hrv, hmv⟩
    rw [ite_eq_right hle]; unfold compileCodeWithRand
    exact (h1.seq (ExecBounded.branch_pos hcond hv')).mono (by omega)

/-- Frontier-bounded simulation of deterministic `compileCode` across both growing (`w₁ ≤ w₂`) and
shrinking (`w₂ < w₁ ≤ C * w₂`) regimes under the tight frontier `base + packedWords S w₁ w₂`. -/
theorem compileCode_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCode isExact C c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileCodeWithRand_execBounded _ _ hw₂ hC hfit htb hrel h

end Cslib.WordRAM.WordSize

end
