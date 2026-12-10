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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core bidirectional Word-RAM word-size compiler

This original module compiles structured Word-RAM programs `Cslib.WordRAM.Code (wordBasis isExact)
  r`
over either `Basis.exact` (`isExact = true`) or `Basis.standard` (`isExact = false`) into
`Cslib.WordRAM.Code .exact` programs running at a runtime target word width `w₂` while storing `S`
active `w₁`-bit logical words tightly in `[base, base + packedWords S w₁ w₂)` (zero slack words
beyond `⌈S * w₁ / w₂⌉`, reusing `Cslib.WordRAM.WordSize.BitStream`). Target programs transport to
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
  `Cslib.WordRAM.Multiword.Exact`. Because target code is uniform in `w₂`, compile-time literals
  `c ≥ 4` are synthesized in base `2`, contributing an explicit `(3 * C) * (Nat.log 2 c + 1)` term
  to `multiStepFactor C (maxConstBits c)` while literals `c < 4` use a direct `.const`.
* **Runtime-dispatched bidirectional entry:** `compileCodeWithRand` and `compileCode` inspect `w₂`
  via `Op.exactWidth` and route `w₁ ≤ w₂` through the single-register fast path (converting the `r`
  register files once at entry and exit) and `w₂ < w₁` through the multi-limb path.

Every compiled memory, multi-limb arithmetic, and dispatch routine executes `Op.exactWidth` and
therefore reads the ambient word width (`Code.ReadsWidth`). The `WithRand` entry points take a
caller-supplied translation hook for `Code.rand` so randomized compilers can reuse the entire
deterministic translation without duplication.

## Main definitions

* `Cslib.WordRAM.WordSize.wordBasis`: selects `Basis.exact` (`true`) or `Basis.standard` (`false`).
* `Cslib.WordRAM.WordSize.maxConstBits`: maximum base-2 bit length (`Nat.log 2 c + 1`) of constant
  literals appearing in a structured program (`0` if none).
* `Cslib.WordRAM.WordSize.loadWordConstCode`: base-2 synthesis of a single-word literal using direct
  `.const` for `c < 4`.
* `Cslib.WordRAM.WordSize.splitWordCode`, `Cslib.WordRAM.WordSize.loadConstCode`,
  `Cslib.WordRAM.WordSize.assembleSatCode`, `Cslib.WordRAM.WordSize.assembleLimbsCode`:
  register-only half-word limb conversion and saturated/word-bounded assembly helpers.
* `Cslib.WordRAM.WordSize.singleRegs`, `Cslib.WordRAM.WordSize.singleStepFactor`,
  `Cslib.WordRAM.WordSize.SingleRel`, `Cslib.WordRAM.WordSize.compileOpSingle`,
  `Cslib.WordRAM.WordSize.compileCodeSingleWithRand`, `Cslib.WordRAM.WordSize.compileCodeSingle`:
  single-register growing compiler.
* `Cslib.WordRAM.WordSize.multiScratchCount`, `Cslib.WordRAM.WordSize.multiRegs`,
  `Cslib.WordRAM.WordSize.multiStepFactor`, `Cslib.WordRAM.WordSize.MultiRel`,
  `Cslib.WordRAM.WordSize.compileCondMulti`, `Cslib.WordRAM.WordSize.compileOpMulti`,
  `Cslib.WordRAM.WordSize.compileCodeMultiWithRand`, `Cslib.WordRAM.WordSize.compileCodeMulti`:
  multi-limb compiler for `d = 3 * C` digits per logical register.
* `Cslib.WordRAM.WordSize.bidirRegs`, `Cslib.WordRAM.WordSize.bidirSingleMap`,
  `Cslib.WordRAM.WordSize.unpackAllRegsCode`, `Cslib.WordRAM.WordSize.packAllRegsCode`,
  `Cslib.WordRAM.WordSize.compileCodeWithRand`, `Cslib.WordRAM.WordSize.compileCode`:
  runtime-dispatched bidirectional compiler.

## Main results

* `loadWordConstCode_isRegOnlyCode`, `loadWordConstCode_exec`: constant synthesis in a single word.
* `splitWordCode_isRegOnlyCode`, `splitWordCode_exec`, `loadConstCode_isRegOnlyCode`,
  `loadConstCode_exec`, `assembleSatCode_isRegOnlyCode`, `assembleSatCode_exec`,
  `assembleLimbsCode_isRegOnlyCode`, `assembleLimbsCode_exec`: limb conversion specifications.
* `compileOpSingle_execBounded`, `compileCodeSingleWithRand_execBounded`,
  `compileCodeSingle_execBounded`: frontier-bounded simulation for `w₁ ≤ w₂`.
* `compileCondMulti_execBounded`, `compileOpMulti_execBounded`,
  `compileCodeMultiWithRand_execBounded`, `compileCodeMulti_execBounded`: frontier-bounded
  simulation for `w₁ ≤ C * w₂` and `2 ≤ w₂`.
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

private theorem two_pow_le_radix_pow {d w₁ w₂ : ℕ} (hcap : w₁ ≤ d * (w₂ / 2)) :
    2 ^ w₁ ≤ radix w₂ ^ d := by
  rw [radix, ← pow_mul, Nat.mul_comm]
  exact Nat.pow_le_pow_right Nat.two_pos hcap

private theorem fits_idx_of_packed {base S w₁ w₂ idx : ℕ} (hw₂ : 0 < w₂)
    (hidx_lt : Fits w₁ idx) (hidx : idx < S) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) :
    Fits w₂ idx := by
  rcases le_or_gt w₁ w₂ with hle | hgt
  · exact hidx_lt.mono hle
  · have h1 : S * w₂ ≤ S * w₁ := Nat.mul_le_mul_left S hgt.le
    have h2 : S * w₁ ≤ w₂ * packedWords S w₁ w₂ := mul_le_mul_packedWords hw₂
    have h3 : S ≤ packedWords S w₁ w₂ := Nat.le_of_mul_le_mul_left (by nlinarith) hw₂
    exact lt_of_lt_of_le hidx (h3.trans (by omega))

private theorem value_append {r : ℕ} (β : ℕ) (x : Data r) (as bs : List (Fin r)) :
    value β x (as ++ bs) = value β x as + β ^ as.length * value β x bs := by
  simp only [value, List.map_append, Nat.ofDigits_append, List.length_map]

private theorem value_reverse_aux {r : ℕ} (β : ℕ) (x : Data r) (ds : List (Fin r)) (acc : ℕ) :
    ds.reverse.foldl (fun a i => a * β + x.regs i) acc =
      acc * β ^ ds.length + value β x ds := by
  induction ds generalizing acc with
  | nil => simp [value]
  | cons d ds ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      value_cons, List.length_cons, pow_succ, ih]
    ring

private theorem execSkip {B : Basis} {r w : ℕ} {x : Data r} : ExecWithin (B := B) w .skip x x 0 :=
  ⟨0, le_rfl, Program.Exec.skip⟩

/-- `Multiword.Bounded` transfers between register lists with identical values. -/
theorem bounded_of_map_eq {r₁ r₂ β : ℕ} {x₁ : Data r₁} {x₂ : Data r₂}
    {ds₁ : List (Fin r₁)} {ds₂ : List (Fin r₂)} (hmap : ds₂.map x₂.regs = ds₁.map x₁.regs)
    (hbd : Bounded β x₁ ds₁) : Bounded β x₂ ds₂ := by
  intro i hi
  obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp (hmap ▸ List.mem_map_of_mem (f := x₂.regs) hi)
  exact hjeq ▸ hbd j hj

/-- `Multiword.value` agrees on register lists with identical values. -/
theorem value_of_map_eq {r₁ r₂ β : ℕ} {x₁ : Data r₁} {x₂ : Data r₂}
    {ds₁ : List (Fin r₁)} {ds₂ : List (Fin r₂)} (hmap : ds₂.map x₂.regs = ds₁.map x₁.regs) :
    value β x₂ ds₂ = value β x₁ ds₁ :=
  congrArg (Nat.ofDigits β) hmap

private theorem fits_two {w : ℕ} (hw : 2 ≤ w) : Fits w 2 :=
  lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw)

private theorem exactBinWithin {r w : ℕ} {f : BinOp} {d i j : Fin r} {x : Data r} {v : ℕ}
    (hf : f.evalExact (x.regs i) (x.regs j) = some v) (hv : Fits w v) :
    ExecWithin (B := .exact) w (.op (.exactBin f d i j)) x (x.set d v) 1 :=
  ExecWithin.op (by simp only [Op.eval_exactBin, hf, Option.bind_some]; exact Data.put_of_fits hv)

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
`3 * (Nat.log 2 c + 1)` exact-basis instructions (`1` step when `c < 4`), preserving `mem` and all
registers other than `dst` and `tmp`. -/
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
    obtain ⟨z, hz, hzd, hzm, hzf⟩ :=
      loadWordConstCode_exec hne (c / 2) (hc.of_le (Nat.div_le_self _ _)) x
    have hdbl : ExecWithin (B := .exact) w (.op (.exactBin .add dst dst dst)) z
        (z.set dst (c / 2 + c / 2)) 1 :=
      exactBinWithin (by simp [hzd]) (hc.of_le (by omega))
    have h1f : Fits w 1 := Nat.one_lt_two_pow fun hw0 => by
      rw [hw0, Fits, pow_zero] at hc; omega
    split_ifs with hodd
    · let u := (z.set dst (c / 2 + c / 2)).set tmp 1
      have hset1 := ExecWithin.const (B := .exact) (d := tmp) (x := z.set dst (c / 2 + c / 2)) h1f
      have hadd1 : ExecWithin (B := .exact) w (.op (.exactBin .add dst dst tmp)) u
          (u.set dst c) 1 :=
        exactBinWithin (by simp [u, hne]; omega) hc
      refine ⟨u.set dst c, (hz.seq (hdbl.seq (hset1.seq hadd1))).mono (by omega),
        by simp, hzm, fun i hd ht => ?_⟩
      simp [u, hd, ht, hzf i hd ht]
    · have heq : c / 2 + c / 2 = c := by omega
      exact ⟨z.set dst c, (hz.seq ((heq ▸ hdbl).seq execSkip)).mono (by omega),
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
  have hsh : 1 <<< (w / 2) = radix w := by rw [Nat.shiftLeft_eq, one_mul]; rfl
  have h2 := fits_two hw
  have h1 : Fits w 1 := fits_one (by omega)
  have hh : Fits w (w / 2) := (fits_self w).of_le (Nat.div_le_self w 2)
  have hrf := radix_fits hw
  wram_exec [radixSetupCode, fits_self w, h2, h1, hh, hrf, hsh]
  refine ⟨by wram_simp, by wram_simp, rfl, fun i hi => ?_⟩
  obtain ⟨ht, hc, hb, hz⟩ := digit_ne hi
  wram_simp

/-- Input word register for `splitWordCode`. -/
abbrev splitWordIn (d : ℕ) : Fin (d + 5) := ⟨4, by omega⟩

/-- Output little-endian `Multiword.radix w₂` limb registers for `splitWordCode` and
`loadConstCode`. -/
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

private theorem splitWordLoop_exec {r w : ℕ} (_hw : 2 ≤ w) (ds : List (Fin (r + 4)))
    (hdig : ∀ i ∈ ds, IsDigit i) (hnd : ds.Nodup) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hzfit : Fits w (x.regs zero)) :
    ∃ y, ExecWithin w (splitWordLoop ds) x y (2 * ds.length) ∧
      Bounded (radix w) y ds ∧ value (radix w) y ds = x.regs zero % radix w ^ ds.length ∧
      y.regs base = radix w ∧ y.mem = x.mem ∧ ∀ i, i ≠ zero → i ∉ ds → y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil =>
    exact ⟨x, execSkip, by simp [Bounded], by simp [value, Nat.mod_one], hbase, rfl,
      fun _ _ _ => rfl⟩
  | cons d ds ih =>
    have hβ : 0 < radix w := Nat.two_pow_pos _
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨_, _, hdb, hdz⟩ := digit_ne (hdig d List.mem_cons_self)
    let x₀ := x.set d (x.regs zero % radix w)
    let x₁ := x₀.set zero (x.regs zero / radix w)
    have hs1 : ExecWithin (B := .exact) w (.op (.exactBin .mod d zero base)) x x₀ 1 :=
      exactBinWithin (by simp [hbase, hβ.ne']) (hzfit.of_le (Nat.mod_le _ _))
    have hs2 : ExecWithin (B := .exact) w (.op (.exactBin .div zero zero base)) x₀ x₁ 1 :=
      exactBinWithin (by simp [x₀, hbase, hβ.ne', hdb.symm, hdz.symm])
        (hzfit.of_le (Nat.div_le_self _ _))
    obtain ⟨y, hy, hyb, hyval, hybase, hym, hyf⟩ := ih
      (fun i hi => hdig i (List.mem_cons_of_mem d hi)) hnd' x₁
      (by simp [x₁, x₀, hdb.symm, hbase])
      (by simp only [x₁, Data.set_regs,
        Function.update_self]; exact hzfit.of_le (Nat.div_le_self _ _))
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
  obtain ⟨y, hy, hyb, hyval, _, hym, hyf⟩ := splitWordLoop_exec hw₂ (splitWordOut d)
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
    exact ⟨x, execSkip, by simp [Bounded], by simp [value], hbase, rfl, fun _ _ _ _ => rfl⟩
  | cons d ds ih =>
    have hβ : 2 ≤ radix w := one_lt_radix hw
    have hsq : radix w ^ 2 ≤ 2 ^ w := radix_sq_le w
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hdt, hdc, hdb, _⟩ := digit_ne (hdig d List.mem_cons_self)
    have ha : x.regs d < radix w := hbd d List.mem_cons_self
    set t := x.regs d + x.regs d + x.regs carry
    have htfit : Fits w t := by
      have : t < radix w ^ 2 := by dsimp only [t]; nlinarith
      exact this.trans_le hsq
    let x₁ := x.set total (x.regs d + x.regs d)
    let x₂ := x₁.set total t
    let x₃ := x₂.set d (t % radix w)
    let x₄ := x₃.set carry (t / radix w)
    have hs1 : ExecWithin (B := .exact) w (.op (.exactBin .add total d d)) x x₁ 1 :=
      exactBinWithin rfl (htfit.of_le (by omega))
    have hs2 : ExecWithin (B := .exact) w (.op (.exactBin .add total total carry)) x₁ x₂ 1 :=
      exactBinWithin (by simp [x₁, total, carry, t]) htfit
    have hs3 : ExecWithin (B := .exact) w (.op (.exactBin .mod d total base)) x₂ x₃ 1 :=
      exactBinWithin (by simp [x₂, x₁, Fin.ext_iff, total, base, hbase, show radix w ≠ 0 by omega])
        (htfit.of_le (Nat.mod_le _ _))
    have hs4 : ExecWithin (B := .exact) w (.op (.exactBin .div carry total base)) x₃ x₄ 1 :=
      exactBinWithin (by
        have hdt' : total ≠ d := hdt.symm
        have hdb' : base ≠ d := hdb.symm
        wram_simp [x₃, x₂, x₁, hbase, show radix w ≠ 0 by omega])
        (htfit.of_le (Nat.div_le_self _ _))
    have hx₁ds : ∀ i ∈ ds, x₄.regs i = x.regs i := fun i hi => by
      have hid : i ≠ d := fun h => hdnot (h ▸ hi)
      obtain ⟨hit, hic, _, _⟩ := digit_ne (hdig i (List.mem_cons_of_mem d hi))
      wram_simp [x₄, x₃, x₂, x₁]
    have hqle : t / radix w ≤ 1 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp only [t]; omega))
    obtain ⟨y, hy, hyb, hyeq, hybase, hym, hyf⟩ := ih
      (fun i hi => hdig i (List.mem_cons_of_mem d hi)) hnd' x₄
      (by have hdb' : base ≠ d := hdb.symm; wram_simp [x₄, x₃, x₂, x₁, hbase])
      (fun i hi => hx₁ds i hi ▸ hbd i (List.mem_cons_of_mem d hi)) (by simp [x₄, hqle])
    rw [value_congr hx₁ds] at hyeq
    have hyd : y.regs d = t % radix w := by
      rw [hyf d hdt hdc hdnot]
      wram_simp [x₄, x₃]
    refine ⟨y,
      (hs1.seq (hs2.seq (hs3.seq (hs4.seq hy)))).mono (by simp only [List.length_cons]; omega),
      fun i hi => ?_, ?_, hybase, hym, fun i hit hic hid => ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact hyd ▸ Nat.mod_lt t (by omega)
      · exact hyb i hi
    · have hmd : t % radix w + radix w * (t / radix w) = t := Nat.mod_add_div t (radix w)
      have hxc : x₄.regs carry = t / radix w := by simp [x₄]
      rw [hxc] at hyeq
      rw [value_cons, value_cons, hyd, List.length_cons, pow_succ]
      have hscaled := congrArg (radix w * ·) hyeq
      dsimp only [t] at hmd
      linear_combination hscaled + hmd
    · rw [hyf i hit hic (List.not_mem_of_not_mem_cons hid)]
      have hne := List.ne_of_not_mem_cons hid
      wram_simp [x₄, x₃, x₂, x₁]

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
    have := registers_bounds hi; simp [IsDigit]; omega
  have hnd := Multiword.Schoolbook.nodup_registers (r := d + 1) 1 d (by omega)
  unfold loadConstBits
  by_cases h4 : c < 4
  · rw [dite_eq_left h4]
    have hcf : Fits w₂ c := lt_of_lt_of_le h4 (Nat.pow_le_pow_right Nat.two_pos hw₂)
    obtain ⟨y, hy, hyb, hyval, hybase, hym, _⟩ :=
      splitWordLoop_exec hw₂ (splitWordOut d) hdig hnd (x.set zero c) (by simp [hbase])
        (by simp [hcf])
    exact ⟨y, ((ExecWithin.const hcf).seq hy).mono (by simp [splitWordOut, registers]; omega),
      hyb, by simpa [splitWordOut, registers, Nat.mod_eq_of_lt hc] using hyval, hybase, hym⟩
  · rw [dite_eq_right h4]
    have hlog := log2_div_two_add_one (by omega : 4 ≤ c)
    obtain ⟨z, hz, hzb, hzval, hzbase, hzm⟩ :=
      loadConstBits_exec hw₂ d (c / 2) (lt_of_le_of_lt (Nat.div_le_self _ _) hc) x hbase
    have hbf : Fits w₂ (c % 2) := (fits_two hw₂).of_le (by omega)
    have hzb' : Bounded (radix w₂) (z.set carry (c % 2)) (splitWordOut d) := fun i hi => by
      obtain ⟨_, hic, _, _⟩ := digit_ne (hdig i hi)
      rw [Data.set_regs, Function.update_of_ne hic]
      exact hzb i hi
    have hzval' : value (radix w₂) (z.set carry (c % 2)) (splitWordOut d) = c / 2 :=
      (value_congr fun i hi => by
        obtain ⟨_, hic, _, _⟩ := digit_ne (hdig i hi)
        exact Function.update_of_ne hic _ _).trans hzval
    obtain ⟨y, hy, hyb, hyeq, hybase, hym, _⟩ := doubleAddBitLoop_exec hw₂ (splitWordOut d) hdig hnd
      (z.set carry (c % 2)) (by simp [hzbase]) hzb' (by simp; omega)
    have hlen_out : (splitWordOut d).length = d := List.length_ofFn
    have hzc : (z.set carry (c % 2)).regs carry = c % 2 := by simp
    rw [hzval', hzc, hlen_out, Nat.div_add_mod c 2] at hyeq
    have hcarry0 : y.regs carry = 0 := by
      by_contra hne
      have hge : radix w₂ ^ d ≤ y.regs carry * radix w₂ ^ d :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      omega
    have hbd_step : (4 * d + 1) * (Nat.log 2 (c / 2) + 1) + 2 * d + 1 + (1 + 4 * d) ≤
        (4 * d + 1) * (Nat.log 2 c + 1) + 2 * d + 1 := by rw [← hlog]; nlinarith
    exact ⟨y, (hz.seq ((ExecWithin.const hbf).seq hy)).mono (by rw [hlen_out]; exact hbd_step),
      hyb, by rw [hcarry0, zero_mul, add_zero] at hyeq; exact hyeq, hybase, hym.trans hzm⟩
termination_by c

/-- Load literal `c` into the `d` little-endian `Multiword.radix w₂` registers `splitWordOut d`,
using a direct `.const` followed by `splitWordCode` when `c < 4` and MSB-first base-2 synthesis
otherwise. -/
def loadConstCode (d c : ℕ) : Code .exact (d + 5) :=
  if c < 4 then
    .seq (.op (.const (splitWordIn d) c)) (splitWordCode d)
  else
    .seq radixSetupCode (loadConstBits d c)

/-- `loadConstCode` performs no memory accesses or random sampling. -/
theorem loadConstCode_isRegOnlyCode (d c : ℕ) : IsRegOnlyCode (loadConstCode d c) := by
  unfold loadConstCode
  split_ifs
  · exact ⟨trivial, splitWordCode_isRegOnlyCode d⟩
  · exact ⟨radixSetupCode_isRegOnlyCode, loadConstBits_isRegOnlyCode d c⟩

/-- `loadConstCode d c` writes the exact `d`-limb radix representation of any `c < radix w₂ ^ d`
for `2 ≤ w₂` within `(4 * d + 1) * (Nat.log 2 c + 1) + 2 * d + 7` instructions. -/
theorem loadConstCode_exec {w₂ : ℕ} (hw₂ : 2 ≤ w₂) (d c : ℕ) (hc : c < radix w₂ ^ d)
    (x : Data (d + 5)) :
    ∃ y, ExecWithin w₂ (loadConstCode d c) x y ((4 * d + 1) * (Nat.log 2 c + 1) + 2 * d + 7) ∧
      Bounded (radix w₂) y (splitWordOut d) ∧ value (radix w₂) y (splitWordOut d) = c ∧
      y.mem = x.mem := by
  unfold loadConstCode
  split_ifs with h4
  · have hcf : Fits w₂ c := lt_of_lt_of_le h4 (Nat.pow_le_pow_right Nat.two_pos hw₂)
    obtain ⟨y, hy, hyb, hyval, hym, _⟩ := splitWordCode_exec hw₂ d (x.set (splitWordIn d) c)
      (by simp [hcf])
    exact ⟨y, ((ExecWithin.const hcf).seq hy).mono (by omega), hyb,
      by simpa [Nat.mod_eq_of_lt hc] using hyval, hym⟩
  · obtain ⟨u, hu, hub, _, hum, _⟩ := radixSetupCode_exec hw₂ x
    obtain ⟨y, hy, hyb, hyval, _, hym⟩ := loadConstBits_exec hw₂ d c hc u hub
    exact ⟨y, (hu.seq hy).mono (by omega), hyb, hyval, hym.trans hum⟩

/-- Saturation cap register for `assembleSatCode`. -/
abbrev assembleLim (d : ℕ) : Fin (d + 9) := ⟨4, by omega⟩

/-- Output register for `assembleSatCode` and `assembleLimbsCode`. -/
abbrev assembleOut (d : ℕ) : Fin (d + 9) := ⟨5, by omega⟩

/-- Overflow/saturation flag (`0` iff value `≤` cap, `1` otherwise) for `assembleSatCode` and
`assembleLimbsCode`. -/
abbrev assembleSat (d : ℕ) : Fin (d + 9) := ⟨6, by omega⟩

private abbrev assembleQuot (d : ℕ) : Fin (d + 9) := ⟨7, by omega⟩
private abbrev assembleRem (d : ℕ) : Fin (d + 9) := ⟨8, by omega⟩

/-- Input little-endian `Multiword.radix w₂` limb slice for `assembleSatCode` and
`assembleLimbsCode`. -/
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
      ∀ i : Fin (d + 9), i ≠ total → i ≠ assembleOut d → i ≠ assembleSat d → y.regs i = x.regs i :=
        by
  intro acc'
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  have hdm : lim = lim / radix w₂ * radix w₂ + lim % radix w₂ := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod lim (radix w₂)).symm
  have hrl : lim % radix w₂ < radix w₂ := Nat.mod_lt lim (by omega)
  have hsat_code {hgt : lim < acc'} :
      ∃ y, ExecWithin w₂ (assembleSetSat d) x y 2 ∧
        y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ acc' ≤ lim) ∧
        y.regs (assembleOut d) = min acc' lim ∧ y.mem = x.mem ∧
        ∀ i : Fin (d + 9), i ≠ total → i ≠ assembleOut d → i ≠ assembleSat d →
          y.regs i = x.regs i := by
    have h1f : Fits w₂ 1 := fits_one (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hw₂))
    have hne : assembleLim d ≠ assembleSat d := by simp [Fin.ext_iff, assembleLim, assembleSat]
    have hs1 : ExecWithin (B := .exact) w₂ (.op (.const (assembleSat d) 1)) x
        (x.set (assembleSat d) 1) 1 := ExecWithin.const h1f
    have hs2 : ExecWithin (B := .exact) w₂ (.op (.copy (assembleOut d) (assembleLim d)))
        (x.set (assembleSat d) 1) ((x.set (assembleSat d) 1).set (assembleOut d) lim) 1 := by
      have hr : (x.set (assembleSat d) 1).regs (assembleLim d) = lim := by
        simp [hlimr]
      exact hr ▸ ExecWithin.copy
    exact ⟨_, hs1.seq hs2, by simp, by simp [Nat.not_le.mpr hgt],
      by simp [Nat.min_eq_right hgt.le], rfl, fun i _ ho hs => by wram_simp⟩
  have hmul_code (heq : x.regs (assembleOut d) = acc) (hle : acc' ≤ lim) :
      ∃ y, ExecWithin w₂ (assembleMulAdd d a) x y 2 ∧
        y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ acc' ≤ lim) ∧
        y.regs (assembleOut d) = min acc' lim ∧ y.mem = x.mem ∧
        ∀ i : Fin (d + 9), i ≠ total → i ≠ assembleOut d → i ≠ assembleSat d →
          y.regs i = x.regs i := by
    have hmul_f : Fits w₂ (acc * radix w₂) := hlim.of_le (Nat.le_trans (Nat.le_add_right _ _) hle)
    have hne : a ≠ total := fun h => by subst h; simp at ha9
    have hiff : acc ≤ lim ↔ acc' ≤ lim :=
      ⟨fun _ => hle, fun _ => Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.le_trans (Nat.le_add_right _ _) hle)⟩
    exact ⟨(x.set total (acc * radix w₂)).set (assembleOut d) acc',
      (exactBinWithin (by simp [heq, hbase]) hmul_f).seq
        (exactBinWithin (by wram_simp [acc']) (hlim.of_le hle)),
      by simpa using hsat_le, by simpa [hsat] using hiff,
      by simp [Nat.min_eq_left hle], rfl, fun i ht ho _ => by wram_simp⟩
  by_cases hs1 : x.regs (assembleSat d) = 1
  · have hgt : lim < acc := Nat.lt_of_not_ge fun h => by rw [hsat.mpr h] at hs1; omega
    have hgt' : lim < acc' := by dsimp only [acc']; nlinarith
    exact ⟨x, (ExecWithin.branch_pos (by change x.regs (assembleSat d) = x.regs carry; omega)
        execSkip).mono (by decide),
      hsat_le, by simp [hs1, Nat.not_le.mpr hgt'], by rw [hout, Nat.min_eq_right hgt.le,
        Nat.min_eq_right hgt'.le], rfl, fun _ _ _ _ => rfl⟩
  · have hacc_le : acc ≤ lim := hsat.mp (by omega)
    have hout_eq : x.regs (assembleOut d) = acc := by rw [hout, Nat.min_eq_left hacc_le]
    have hns1 : ¬(Cond.eq (assembleSat d) carry).Holds x := by
      change x.regs (assembleSat d) ≠ x.regs carry; omega
    by_cases h1 : lim / radix w₂ < acc
    · have hgt' : lim < acc' := by dsimp only [acc']; nlinarith
      obtain ⟨y, hy, hr⟩ := hsat_code (hgt := hgt')
      exact ⟨y, (ExecWithin.branch_neg hns1
        (ExecWithin.branch_pos (by simp [Cond.Holds, hq, hout_eq, h1]) hy)).mono (by decide), hr⟩
    · have hn1 : ¬(Cond.lt (assembleQuot d) (assembleOut d)).Holds x := by
        simp [Cond.Holds, hq, hout_eq, h1]
      by_cases h2 : acc = lim / radix w₂
      · have hy2 : (Cond.eq (assembleOut d) (assembleQuot d)).Holds x := by
          simp [Cond.Holds, hq, hout_eq, h2]
        by_cases h3 : lim % radix w₂ < x.regs a
        · obtain ⟨y, hy, hr⟩ := hsat_code (hgt := by dsimp only [acc']; nlinarith)
          exact ⟨y, (ExecWithin.branch_neg hns1 (ExecWithin.branch_neg hn1
            (ExecWithin.branch_pos hy2 (ExecWithin.branch_pos
              (by simp [Cond.Holds, hrem, h3]) hy)))).mono (by decide), hr⟩
        · obtain ⟨y, hy, hr⟩ := hmul_code hout_eq (by dsimp only [acc']; nlinarith)
          exact ⟨y, (ExecWithin.branch_neg hns1 (ExecWithin.branch_neg hn1
            (ExecWithin.branch_pos hy2 (ExecWithin.branch_neg
              (by simp [Cond.Holds, hrem, h3]) hy)))).mono (by decide), hr⟩
      · have hlt : acc + 1 ≤ lim / radix w₂ := by omega
        obtain ⟨y, hy, hr⟩ := hmul_code hout_eq (by dsimp only [acc']; nlinarith)
        exact ⟨y, (ExecWithin.branch_neg hns1 (ExecWithin.branch_neg hn1
          (ExecWithin.branch_neg (by simp [Cond.Holds, hq, hout_eq, h2]) hy))).mono (by decide), hr⟩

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
  | nil => exact ⟨x, execSkip, hsat_le, hsat, hout, rfl, fun _ _ => rfl⟩
  | cons a ds ih =>
    obtain ⟨z, hz, hzs_le, hzs, hzo, hzm, hzf⟩ := assembleStep_exec hw₂ hlim
      (hds a List.mem_cons_self) hbase hcarry hlimr hq hrem (hbd a List.mem_cons_self)
      hsat_le hsat hout
    have hfr9 : ∀ i : Fin (d + 9), 9 ≤ i.val → z.regs i = x.regs i := fun i hi =>
      hzf i (by intro h; subst h; simp at hi) (by intro h; subst h; simp at hi)
        (by intro h; subst h; simp at hi)
    have hfr_lt : ∀ i : Fin (d + 9), i.val ∈ ({1, 2, 4, 7, 8} : Finset ℕ) → z.regs i = x.regs i :=
      fun i hi => hzf i (by intro h; subst h; simp at hi)
        (by intro h; subst h; simp at hi)
        (by intro h; subst h; simp at hi)
    obtain ⟨y, hy, hys_le, hys, hyo, hym, hyf⟩ := ih (fun i hi => hds i (List.mem_cons_of_mem a hi))
      (acc * radix w₂ + x.regs a) z ((hfr_lt base (by simp)).trans hbase)
      ((hfr_lt carry (by simp)).trans hcarry)
      ((hfr_lt (assembleLim d) (by simp)).trans hlimr)
      ((hfr_lt (assembleQuot d) (by simp)).trans hq)
      ((hfr_lt (assembleRem d) (by simp)).trans hrem)
      (fun i hi => hfr9 i (hds i (List.mem_cons_of_mem a hi)) ▸ hbd i (List.mem_cons_of_mem a hi))
      hzs_le hzs hzo
    have hfold : ds.foldl (fun u i => u * radix w₂ + z.regs i) (acc * radix w₂ + x.regs a) =
        ds.foldl (fun u i => u * radix w₂ + x.regs i) (acc * radix w₂ + x.regs a) := by
      have aux : ∀ (l : List (Fin (d + 9))) (s : ℕ), (∀ i ∈ l, z.regs i = x.regs i) →
          l.foldl (fun u i => u * radix w₂ + z.regs i) s =
            l.foldl (fun u i => u * radix w₂ + x.regs i) s := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons b bs ihb =>
          intro s hl
          simp only [List.foldl_cons, hl b List.mem_cons_self]
          exact ihb _ fun i hi => hl i (List.mem_cons_of_mem b hi)
      exact aux ds _ fun i hi => hfr9 i (hds i (List.mem_cons_of_mem a hi))
    rw [hfold] at hys hyo
    exact ⟨y, (hz.seq hy).mono (by simp; omega), hys_le, hys, hyo, hym.trans hzm,
      fun i hi => (hyf i hi).trans (hfr9 i hi)⟩

/-- Assemble `d` little-endian `Multiword.radix w₂` digits in `assembleIn d` saturated above by
`assembleLim d`, writing `min val lim` to `assembleOut d` and `0`/`1` (`0 ↔ val ≤ lim`) to
`assembleSat d` without overflowing `2 ^ w₂`. -/
def assembleSatCode (d : ℕ) : Code .exact (d + 9) :=
  .seq radixSetupCode <|
  .seq (.op (.exactBin .div (assembleQuot d) (assembleLim d) base)) <|
  .seq (.op (.exactBin .mod (assembleRem d) (assembleLim d) base)) <|
  .seq (.op (.const (assembleOut d) 0)) <|
  .seq (.op (.const (assembleSat d) 0)) <|
  assembleLoop d (assembleIn d).reverse

/-- `assembleSatCode` performs no memory accesses or random sampling. -/
theorem assembleSatCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (assembleSatCode d) :=
  ⟨radixSetupCode_isRegOnlyCode, trivial, trivial, trivial, trivial, assembleLoop_isRegOnlyCode _ _⟩

/-- `assembleSatCode d` runs in `9 * d + 9` instructions for any `2 ≤ w₂` and word-fitting cap
`lim`, including `lim = 0` and `lim = 2 ^ w₂ - 1`. -/
theorem assembleSatCode_exec {w₂ d : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (d + 9))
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
    have hne : i ≠ assembleSat d ∧ i ≠ assembleOut d ∧ i ≠ assembleRem d ∧ i ≠ assembleQuot d := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at hi
    simp only [u₄, u₃, u₂, u₁, Data.set_regs, Function.update_of_ne hne.1,
      Function.update_of_ne hne.2.1, Function.update_of_ne hne.2.2.1,
      Function.update_of_ne hne.2.2.2, h9 i hi]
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

/-- `assembleLimbsCode d` runs in `9 * d + 15` instructions for `2 ≤ w₂` and returns the exact
unsigned value in `assembleOut d` whenever `Fits w₂ (value (radix w₂) x (assembleIn d))`. -/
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
  have hpowf : Fits w₂ (2 ^ (w₂ - 1)) := hmax.of_le (by omega)
  have h1f : Fits w₂ 1 := fits_one (by omega)
  let x₁ := x.set total w₂
  let x₂ := x₁.set carry 1
  let x₃ := x₂.set total (w₂ - 1)
  let x₄ := x₃.set base (2 ^ (w₂ - 1))
  let x₅ := x₄.set total (2 ^ (w₂ - 1) - 1)
  let x₆ := x₅.set (assembleLim d) (2 ^ w₂ - 1)
  have h1 : ExecWithin (B := .exact) w₂ (.op (.exactWidth total)) x x₁ 1 :=
    ExecWithin.alu rfl (fits_self w₂)
  have h2 : ExecWithin (B := .exact) w₂ (.op (.const carry 1)) x₁ x₂ 1 := ExecWithin.const h1f
  have h3 : ExecWithin (B := .exact) w₂ (.op (.exactBin .sub total total carry)) x₂ x₃ 1 :=
    exactBinWithin (by simp [x₂, x₁, Function.update_of_ne, total, carry]; omega)
      ((fits_self w₂).of_le (Nat.sub_le _ _))
  have h4 : ExecWithin (B := .exact) w₂ (.op (.exactBin .shiftLeft base carry total)) x₃ x₄ 1 :=
    exactBinWithin (by simp [x₃, x₂, Function.update_of_ne, total, carry, hsh]) hpowf
  have h5 : ExecWithin (B := .exact) w₂ (.op (.exactBin .sub total base carry)) x₄ x₅ 1 :=
    exactBinWithin (by simp [x₄, x₃, x₂, Function.update_of_ne, Fin.ext_iff, base, total, carry,
      h1le])
      (hpowf.of_le (Nat.sub_le _ _))
  have h6 : ExecWithin (B := .exact) w₂ (.op (.exactBin .add (assembleLim d) base total)) x₅ x₆ 1 :=
    exactBinWithin (by simp [x₅, x₄, Function.update_of_ne, Fin.ext_iff, base, total, hp]) hmax
  have hx₆in : ∀ i ∈ assembleIn d, x₆.regs i = x.regs i := fun i hi => by
    have h := registers_bounds hi
    have h1n : i ≠ assembleLim d := by intro he; subst he; simp at h
    have h2n : i ≠ total := by intro he; subst he; simp at h
    have h3n : i ≠ base := by intro he; subst he; simp at h
    have h4n : i ≠ carry := by intro he; subst he; simp at h
    wram_simp [x₆, x₅, x₄, x₃, x₂, x₁]
  obtain ⟨y, hy, hys_le, hys, hyo, hym, hyf⟩ := assembleSatCode_exec hw₂ x₆ (by simp [x₆, hmax])
    (fun i hi => hx₆in i hi ▸ hbd i hi)
  rw [value_congr hx₆in] at hys hyo
  refine ⟨y, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq hy)))))).mono (by omega),
    hys_le, ?_, by simpa [x₆] using hyo, hym, fun i hi => (hyf i hi).trans (hx₆in i hi)⟩
  simpa [x₆, Fits, Nat.le_sub_one_iff_lt (Nat.two_pow_pos w₂)] using hys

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

private theorem singleRel_set_reg {r base S w₁ w₂ : ℕ} {src : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (hle : w₁ ≤ w₂) (d : Fin r) {v : ℕ}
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

private theorem compileBinSingle_execBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hle : w₁ ≤ w₂) (f : BinOp) (d i j : Fin r) {src : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) {v : ℕ}
    (hev : evalWordBin isExact f (src.regs i) (src.regs j) = some v) (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileBinSingle isExact f d i j) tgt y 4 ∧
      SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  have hexact (hf : f.evalExact (src.regs i) (src.regs j) = some v) :
      ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (.op (.exactBin f (singleReg r d) (singleReg r i) (singleReg r j))) tgt y 4 ∧
        SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
    ⟨_, (exactBinBounded (by rw [hrel.reg_eq, hrel.reg_eq]; exact hf) (hv.mono hle)).mono
        (by omega), singleRel_set_reg hrel hle d hv, fun _ _ => rfl⟩
  cases isExact
  · simp only [evalWordBin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
    subst hev
    cases f with
    | sub =>
      by_cases hlt : src.regs i < src.regs j
      · have hv0 : BinOp.sub.eval (src.regs i) (src.regs j) = 0 := by simp; omega
        rw [hv0]
        exact ⟨_, (ExecBounded.branch_pos (by simp [hrel.reg_eq, hlt])
          (ExecBounded.const (fits_zero w₂))).mono (by omega),
          singleRel_set_reg hrel hle d (fits_zero w₁), fun _ _ => rfl⟩
      · exact ⟨_, (ExecBounded.branch_neg (by simp [hrel.reg_eq, hlt])
          (exactBinBounded (by rw [hrel.reg_eq, hrel.reg_eq]; simp [Nat.le_of_not_lt hlt])
            (hv.mono hle))).mono (by omega), singleRel_set_reg hrel hle d hv, fun _ _ => rfl⟩
    | div =>
      let t0 := tgt.set (singleScratch r 0) 0
      have ht0 : SingleRel r base S w₁ w₂ src t0 :=
        { hrel with
          tgt_bounded := hrel.tgt_bounded.set (fits_zero w₂)
          base_eq := by simpa [t0, singleBaseReg, singleScratch] using hrel.base_eq
          width_eq := by simpa [t0, singleWidthReg, singleScratch] using hrel.width_eq
          reg_eq := fun k => by
            simpa [t0, singleReg, singleScratch, show k.val ≠ r + 2 by omega] using hrel.reg_eq k }
      by_cases hz : src.regs j = 0
      · have hv0 : BinOp.div.eval (src.regs i) (src.regs j) = 0 := by simp [hz]
        rw [hv0]
        exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
          (ExecBounded.branch_pos (by simp [t0, ht0.reg_eq, hz])
            (ExecBounded.const (fits_zero w₂)))).mono (by omega),
          singleRel_set_reg ht0 hle d (fits_zero w₁), fun _ _ => rfl⟩
      · exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
          (ExecBounded.branch_neg (by simp [t0, ht0.reg_eq, hz])
            (exactBinBounded (by rw [ht0.reg_eq, ht0.reg_eq]; simp [hz]) (hv.mono hle)))).mono
          (by omega), singleRel_set_reg ht0 hle d hv, fun _ _ => rfl⟩
    | mod =>
      let t0 := tgt.set (singleScratch r 0) 0
      have ht0 : SingleRel r base S w₁ w₂ src t0 :=
        { hrel with
          tgt_bounded := hrel.tgt_bounded.set (fits_zero w₂)
          base_eq := by simpa [t0, singleBaseReg, singleScratch] using hrel.base_eq
          width_eq := by simpa [t0, singleWidthReg, singleScratch] using hrel.width_eq
          reg_eq := fun k => by
            simpa [t0, singleReg, singleScratch, show k.val ≠ r + 2 by omega] using hrel.reg_eq k }
      by_cases hz : src.regs j = 0
      · have hvi : BinOp.mod.eval (src.regs i) (src.regs j) = src.regs i := by simp [hz]
        rw [hvi]
        exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
          (ExecBounded.branch_pos (by simp [t0, ht0.reg_eq, hz])
            (ht0.reg_eq i ▸ ExecBounded.copy))).mono (by omega),
          singleRel_set_reg ht0 hle d (hrel.src_regs_lt i), fun _ _ => rfl⟩
      · exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
          (ExecBounded.branch_neg (by simp [t0, ht0.reg_eq, hz])
            (exactBinBounded (by rw [ht0.reg_eq, ht0.reg_eq]; simp [hz]) (hv.mono hle)))).mono
          (by omega), singleRel_set_reg ht0 hle d hv, fun _ _ => rfl⟩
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
    simpa [Data.extend, Function.extend_apply' _ _ _ (show ¬∃ k, singleScratch r k = singleBaseReg r
      from fun ⟨k, hk⟩ => by simp [singleScratch, singleBaseReg] at hk; omega)] using hrel.base_eq
  width_eq := by
    simpa [Data.extend,
      Function.extend_apply' _ _ _ (show ¬∃ k, singleScratch r k = singleWidthReg r
      from fun ⟨k, hk⟩ => by simp [singleScratch, singleWidthReg] at hk; omega)] using hrel.width_eq
  reg_eq i := by
    have hnot : ¬∃ k, singleScratch r k = singleReg r i := fun ⟨k, hk⟩ => by
      simp [singleScratch, singleReg] at hk; omega
    simpa [Data.extend, Function.extend_apply' _ _ _ hnot, hregs i] using hrel.reg_eq i
  packed := hpack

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
  have hsinj := singleScratch_injective r
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    exact ⟨_, (ExecBounded.const (hv.mono hle)).mono (by decide),
      singleRel_set_reg hrel hle d hv, fun _ _ => rfl⟩
  | copy d s =>
    cases he
    exact ⟨_, (hrel.reg_eq s ▸ ExecBounded.copy).mono (by decide),
      singleRel_set_reg hrel hle d (hrel.src_regs_lt s), fun _ _ => rfl⟩
  | alu f d args =>
    obtain ⟨v, hv_int, hv, rfl⟩ := Op.eval_alu_eq_some.mp he
    cases isExact with
    | false =>
      cases f with
      | width =>
        cases hv_int
        exact ⟨_, (copyEq hrel.width_eq).mono (by decide),
          singleRel_set_reg hrel hle d hv, fun _ _ => rfl⟩
      | bin f =>
        exact (compileBinSingle_execBounded hle (isExact := false) f d (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp
          fun _ ⟨hx, hr, hm⟩ => ⟨hx.mono (by decide), hr, hm⟩
    | true =>
      cases f with
      | width =>
        cases hv_int
        exact ⟨_, (copyEq hrel.width_eq).mono (by decide),
          singleRel_set_reg hrel hle d hv, fun _ _ => rfl⟩
      | bin f =>
        exact (compileBinSingle_execBounded hle (isExact := true) f d (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp
          fun _ ⟨hx, hr, hm⟩ => ⟨hx.mono (by decide), hr, hm⟩
  | load d a =>
    cases he
    let t0 := tgt.set (singleScratch r 0) base
    let t1 := t0.set (singleScratch r 1) (src.regs a)
    let t2 := t1.set (singleScratch r 9) w₁
    have h0 := copyEq (w := w₂) (L := base + packedWords S w₁ w₂) (d :=
      singleScratch r 0) hrel.base_eq
    have h1 := copyEq (w := w₂) (L := base + packedWords S w₁ w₂) (d := singleScratch r 1) (x := t0)
      (by
        have hne : singleReg r a ≠ singleScratch r 0 := by
          simp [Fin.ext_iff, singleReg, singleScratch]; omega
        exact (Function.update_of_ne hne _ _).trans (hrel.reg_eq a))
    have h2 := copyEq (w := w₂) (L := base + packedWords S w₁ w₂) (d := singleScratch r 9) (x := t1)
      (by
        have hne1 : singleWidthReg r ≠ singleScratch r 1 := by
          simp [Fin.ext_iff, singleWidthReg, singleScratch]
        have hne0 : singleWidthReg r ≠ singleScratch r 0 := by
          simp [Fin.ext_iff, singleWidthReg, singleScratch]
        exact (Function.update_of_ne hne1 _ _).trans ((Function.update_of_ne hne0 _ _).trans
          hrel.width_eq))
    have ht2b : t2.Bounded w₂ := (h0.seq (h1.seq h2)).bounded hrel.tgt_bounded
    obtain ⟨y, hy, hym, _, _, hy2⟩ := readWordSingleCode_execBounded
      (x := t2.comap (singleScratch r)) hw₂ hle hb hfit
      ⟨fun i => ht2b.1 _, ht2b.2⟩
      (by simp only [Data.comap_regs, t2, t1, t0]; wram_simp)
      (by simp only [Data.comap_regs, t2, t1]; wram_simp)
      (by simp only [Data.comap_regs, t2]; wram_simp)
    have ht2rel : SingleRel r base S w₁ w₂ src t2 :=
      ⟨ht2b, hrel.src_regs_lt,
        (Function.update_of_ne (fun h => by
          have : r = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
          ((Function.update_of_ne (fun h => by
            have : r = r + 2 + 1 := congrArg Fin.val h; omega) _ _).trans
            ((Function.update_of_ne (fun h => by
              have : r = r + 2 + 0 := congrArg Fin.val h; omega) _ _).trans
              hrel.base_eq)),
        (Function.update_of_ne (fun h => by
          have : r + 1 = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
          ((Function.update_of_ne (fun h => by
            have : r + 1 = r + 2 + 1 := congrArg Fin.val h; omega) _ _).trans
            ((Function.update_of_ne (fun h => by
              have : r + 1 = r + 2 + 0 := congrArg Fin.val h; omega) _ _).trans
              hrel.width_eq)),
        fun i => (Function.update_of_ne (fun h => by
          have : i.val = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
          ((Function.update_of_ne (fun h => by
            have : i.val = r + 2 + 1 := congrArg Fin.val h; omega) _ _).trans
            ((Function.update_of_ne (fun h => by
              have : i.val = r + 2 + 0 := congrArg Fin.val h; omega) _ _).trans
              (hrel.reg_eq i))),
        hrel.packed⟩
    have hrn := h0.seq (h1.seq (h2.seq (hy.rename hsinj)))
    have hrel' := singleRel_of_scratch (src := src) (src' := src) ht2rel
      (hrn.bounded hrel.tgt_bounded) hrel.src_regs_lt (fun _ => rfl)
      (by simpa [t2, t1, t0, hym] using hrel.packed)
    have hv : y.regs 2 = src.mem (src.regs a) := hy2.trans (hrel.packed.read_eq _ hb)
    have hext2 : (y.extend (singleScratch r) t2).regs (singleScratch r 2) = src.mem (src.regs a) :=
      (hsinj.extend_apply y.regs t2.regs 2).trans hv
    exact ⟨_, (h0.seq (h1.seq (h2.seq ((hy.rename hsinj).seq (copyEq hext2))))).mono (by decide),
      singleRel_set_reg hrel' hle d (hrel.packed.read_eq _ hb ▸ readWord_lt base w₁ w₂ tgt.mem _),
      fun addr _ => by simp [t2, t1, t0, hym]⟩
  | store a s =>
    cases he
    let t0 := tgt.set (singleScratch r 0) base
    let t1 := t0.set (singleScratch r 1) (src.regs a)
    let t2 := t1.set (singleScratch r 2) (src.regs s)
    let t3 := t2.set (singleScratch r 9) w₁
    have h0 := copyEq (w := w₂) (L := base + packedWords S w₁ w₂) (d :=
      singleScratch r 0) hrel.base_eq
    have h1 := copyEq (w := w₂) (L := base + packedWords S w₁ w₂) (d := singleScratch r 1) (x := t0)
      (by
        have hne : singleReg r a ≠ singleScratch r 0 := by
          simp [Fin.ext_iff, singleReg, singleScratch]; omega
        exact (Function.update_of_ne hne _ _).trans (hrel.reg_eq a))
    have h2 := copyEq (w := w₂) (L := base + packedWords S w₁ w₂) (d := singleScratch r 2) (x := t1)
      (by
        have hne1 : singleReg r s ≠ singleScratch r 1 := by
          simp [Fin.ext_iff, singleReg, singleScratch]; omega
        have hne0 : singleReg r s ≠ singleScratch r 0 := by
          simp [Fin.ext_iff, singleReg, singleScratch]; omega
        exact (Function.update_of_ne hne1 _ _).trans ((Function.update_of_ne hne0 _ _).trans
          (hrel.reg_eq s)))
    have h3 := copyEq (w := w₂) (L := base + packedWords S w₁ w₂) (d := singleScratch r 9) (x := t2)
      (by
        have hne2 : singleWidthReg r ≠ singleScratch r 2 := by
          simp [Fin.ext_iff, singleWidthReg, singleScratch]
        have hne1 : singleWidthReg r ≠ singleScratch r 1 := by
          simp [Fin.ext_iff, singleWidthReg, singleScratch]
        have hne0 : singleWidthReg r ≠ singleScratch r 0 := by
          simp [Fin.ext_iff, singleWidthReg, singleScratch]
        exact (Function.update_of_ne hne2 _ _).trans
          ((Function.update_of_ne hne1 _ _).trans ((Function.update_of_ne hne0 _ _).trans
            hrel.width_eq)))
    have ht3b : t3.Bounded w₂ := (h0.seq (h1.seq (h2.seq h3))).bounded hrel.tgt_bounded
    have hneS : ∀ (a b : Fin 10), a ≠ b → singleScratch r a ≠ singleScratch r b :=
      fun _ _ h he => h (hsinj he)
    obtain ⟨y, hy, hym, _⟩ := writeWordSingleCode_execBounded
      (x := t3.comap (singleScratch r)) hw₂ hle hb hfit
      ⟨fun i => ht3b.1 _, ht3b.2⟩
      (by change t3.regs (singleScratch r 0) = base
          simp only [t3, t2, t1, t0, Data.set_regs,
            Function.update_of_ne (hneS 0 9 (by decide)),
            Function.update_of_ne (hneS 0 2 (by decide)),
            Function.update_of_ne (hneS 0 1 (by decide)), Function.update_self])
      (by change t3.regs (singleScratch r 1) = src.regs a
          simp only [t3, t2, t1, Data.set_regs,
            Function.update_of_ne (hneS 1 9 (by decide)),
            Function.update_of_ne (hneS 1 2 (by decide)), Function.update_self])
      (by change t3.regs (singleScratch r 2) = src.regs s
          simp only [t3, t2, Data.set_regs,
            Function.update_of_ne (hneS 2 9 (by decide)), Function.update_self])
      (by change t3.regs (singleScratch r 9) = w₁
          simp only [t3, Data.set_regs, Function.update_self])
    have ht3rel : SingleRel r base S w₁ w₂ src t3 :=
      ⟨ht3b, hrel.src_regs_lt,
        (Function.update_of_ne (fun h => by
          have : r = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
          ((Function.update_of_ne (fun h => by
            have : r = r + 2 + 2 := congrArg Fin.val h; omega) _ _).trans
            ((Function.update_of_ne (fun h => by
              have : r = r + 2 + 1 := congrArg Fin.val h; omega) _ _).trans
              ((Function.update_of_ne (fun h => by
                have : r = r + 2 + 0 := congrArg Fin.val h; omega) _ _).trans
                hrel.base_eq))),
        (Function.update_of_ne (fun h => by
          have : r + 1 = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
          ((Function.update_of_ne (fun h => by
            have : r + 1 = r + 2 + 2 := congrArg Fin.val h; omega) _ _).trans
            ((Function.update_of_ne (fun h => by
              have : r + 1 = r + 2 + 1 := congrArg Fin.val h; omega) _ _).trans
              ((Function.update_of_ne (fun h => by
                have : r + 1 = r + 2 + 0 := congrArg Fin.val h; omega) _ _).trans
                hrel.width_eq))),
        fun i => (Function.update_of_ne (fun h => by
          have : i.val = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
          ((Function.update_of_ne (fun h => by
            have : i.val = r + 2 + 2 := congrArg Fin.val h; omega) _ _).trans
            ((Function.update_of_ne (fun h => by
              have : i.val = r + 2 + 1 := congrArg Fin.val h; omega) _ _).trans
              ((Function.update_of_ne (fun h => by
                have : i.val = r + 2 + 0 := congrArg Fin.val h; omega) _ _).trans
                (hrel.reg_eq i)))),
        hrel.packed⟩
    have hrn := h0.seq (h1.seq (h2.seq (h3.seq (hy.rename hsinj))))
    exact ⟨_, hrn.mono (by decide),
      singleRel_of_scratch ht3rel (hrn.bounded hrel.tgt_bounded) hrel.src_regs_lt (fun _ => rfl)
        (by simpa [t3, t2, t1, t0, hym] using hrel.packed.write hw₂ hb (hrel.src_regs_lt s)),
      fun addr ha =>
        by simpa [t3, t2, t1, t0,
        hym] using writeWord_outside hw₂ tgt.mem hb (src.regs s) (.inl ha)⟩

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

private abbrev scratchEmbed (r d m : ℕ) (hm : m ≤ 7 * d + 14) :
    Fin m → Fin (multiRegs r d) :=
  fun k => ⟨r * d + 4 + k.val, by dsimp [multiRegs, multiScratchCount]; omega⟩

private theorem scratchEmbed_injective (r d m : ℕ) (hm : m ≤ 7 * d + 14) :
    Function.Injective (scratchEmbed r d m hm) :=
  fun _ _ h => Fin.ext (by simp only [scratchEmbed, Fin.mk.injEq] at h; omega)

private theorem multiLimb_lt (r d : ℕ) (i : Fin r) (k : Fin d) :
    (multiLimb r d i k).val < r * d := by
  have : (i.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d i.isLt
  rw [Nat.add_one_mul] at this
  dsimp only [multiLimb]
  omega

/-- `multiLimb r d i` is injective across the `d` limb positions. -/
theorem multiLimb_injective (r d : ℕ) (i : Fin r) : Function.Injective (multiLimb r d i) :=
  fun _ _ h => Fin.ext (by simp only [multiLimb, Fin.mk.injEq] at h; omega)

private theorem multiLimb_ne_of_ne (r d : ℕ) {i j : Fin r} (hne : i ≠ j) (k l : Fin d) :
    multiLimb r d i k ≠ multiLimb r d j l := by
  intro h
  have hv : i.val * d + k.val = j.val * d + l.val := congrArg Fin.val h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : (i.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d hlt
    rw [Nat.add_one_mul] at this; omega
  · have : (j.val + 1) * d ≤ i.val * d := Nat.mul_le_mul_right d hgt
    rw [Nat.add_one_mul] at this; omega

private abbrev scratchSlice (r d off len : ℕ) (h : off + len ≤ 7 * d + 14) :
    Fin len → Fin (multiRegs r d) :=
  fun k => ⟨r * d + 4 + off + k.val, by dsimp [multiRegs, multiScratchCount]; omega⟩

private theorem scratchSlice_injective (r d off len : ℕ) (h : off + len ≤ 7 * d + 14) :
    Function.Injective (scratchSlice r d off len h) :=
  fun _ _ he => Fin.ext (by simp only [scratchSlice, Fin.mk.injEq] at he; omega)

private def copyToScratch (r d : ℕ) (i : Fin r) (off : ℕ) (h : off + d ≤ 7 * d + 14) :
    Code .exact (multiRegs r d) :=
  copyBank (multiLimb r d i) (scratchSlice r d off d h) (multiScratch r d ⟨0,
    by dsimp [multiScratchCount]; omega⟩)

private def copyFromScratch (r d : ℕ) (off : ℕ) (h : off + d ≤ 7 * d + 14) (dst : Fin r) :
    Code .exact (multiRegs r d) :=
  copyBank (scratchSlice r d off d h) (multiLimb r d dst) (multiScratch r d ⟨0,
    by dsimp [multiScratchCount]; omega⟩)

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

private theorem multiRel_frame_ge {r d base S w₁ w₂ : ℕ} {src : Data r}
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

private theorem copyToScratch_exec {r d base S w₁ w₂ L off : ℕ}
    (h : off + d ≤ 7 * d + 14) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (i : Fin r) :
    ∃ y, ExecBounded w₂ L (copyToScratch r d i off h) x y (d + 1) ∧
      MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
      (List.ofFn (scratchSlice r d off d h)).map y.regs = (multiLimbList r d i).map x.regs ∧
      ∀ j : Fin (multiRegs r d), (j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val) →
        y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, hout, hfr⟩ := copyBank_execBounded (multiLimb r d i) (scratchSlice r d off d h)
    (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩) (scratchSlice_injective r d off d h)
    (fun k l he => by
      have hlt := multiLimb_lt r d i k
      have hv : (multiLimb r d i k).val = r * d + 4 + off + l.val := congrArg Fin.val he
      omega) w₂ L x
  have hfr' : ∀ j : Fin (multiRegs r d), (j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val) →
      y.regs j = x.regs j := fun j hj => hfr j fun k hk => by
    have hv := congrArg Fin.val hk; dsimp only at hv; omega
  exact ⟨y, hy, multiRel_frame_ge hrel (hy.bounded hrel.tgt_bounded) (fun j hj =>
    hfr' j (.inl (by omega))) hm,
    hm, by simp [List.map_ofFn, Function.comp_def, hout], hfr'⟩

private theorem copyFromScratch_exec {r d base S w₁ w₂ L off v : ℕ}
    (h : off + d ≤ 7 * d + 14) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r) (hv : Fits w₁ v)
    (hbd : Bounded (radix w₂) x (List.ofFn (scratchSlice r d off d h)))
    (hval : value (radix w₂) x (List.ofFn (scratchSlice r d off d h)) = v) :
    ∃ y, ExecBounded w₂ L (copyFromScratch r d off h dst) x y (d + 1) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hm, hout, hfr⟩ := copyBank_execBounded (scratchSlice r d off d h)
    (multiLimb r d dst) (multiScratch r d ⟨0,
      by dsimp [multiScratchCount]; omega⟩) (multiLimb_injective r d dst)
    (fun k l he => by
      have hlt := multiLimb_lt r d dst l
      have hv : r * d + 4 + off + k.val = (multiLimb r d dst l).val := congrArg Fin.val he
      omega) w₂ L x
  have hmap : (multiLimbList r d dst).map y.regs =
      (List.ofFn (scratchSlice r d off d h)).map x.regs := by
    simp [List.map_ofFn, Function.comp_def, hout]
  refine ⟨y, hy, ⟨hy.bounded hrel.tgt_bounded,
    fun i => by by_cases hi : i = dst <;> simp [hi, hv, hrel.src_regs_lt],
    (hfr _ fun k hk => by
      have hlt := multiLimb_lt r d dst k
      have hv : (multiLimb r d dst k).val = r * d := congrArg Fin.val hk
      omega).trans hrel.base_eq,
    (hfr _ fun k hk => by
      have hlt := multiLimb_lt r d dst k
      have hv : (multiLimb r d dst k).val = r * d + 1 := congrArg Fin.val hk
      omega).trans hrel.width_eq,
    fun i => ?_, fun i => ?_, hm ▸ hrel.packed⟩, hm⟩
  · by_cases hi : i = dst
    · subst hi; exact bounded_of_map_eq hmap hbd
    · intro j hj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      rw [hfr _ fun l => multiLimb_ne_of_ne r d (Ne.symm hi) l k]
      exact hrel.limbs_bounded i _ hj
  · by_cases hi : i = dst
    · subst hi; simpa using (value_of_map_eq hmap).trans hval
    · simpa [hi] using (value_congr fun j hj => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
        exact hfr _ fun l => multiLimb_ne_of_ne r d (Ne.symm hi) l k).trans (hrel.reg_eq i)

private theorem comap_slice_map {r d m off len : ℕ} (hm : m ≤ 7 * d + 14)
    (hoff : off + len ≤ m) (x : Data (multiRegs r d)) :
    (List.ofFn fun k : Fin len => (⟨off + k.val, by omega⟩ : Fin m)).map
        (x.comap (scratchEmbed r d m hm)).regs =
      (List.ofFn (scratchSlice r d off len (by omega))).map x.regs := by
  simp [List.map_ofFn, Function.comp_def, scratchEmbed, scratchSlice, Nat.add_assoc]

private theorem extend_slice_map {r d m off len : ℕ} (hm : m ≤ 7 * d + 14)
    (hoff : off + len ≤ m) (y : Data m) (x : Data (multiRegs r d)) :
    (List.ofFn (scratchSlice r d off len (by omega))).map (y.extend (scratchEmbed r d m hm) x).regs
      =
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
  exact Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => by
    have hv := congrArg Fin.val hk; simp at hv; omega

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
  obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, hfr₁⟩ :=
    copyToScratch_exec (L := L) (by omega : 4 + d ≤ _) hrel i
  obtain ⟨x₂, h₂, hr₂, hm₂, hmap₂, hfr₂⟩ :=
    copyToScratch_exec (L := L) (by omega : 4 + d + d ≤ _) hr₁ j
  have hmap₁' : (List.ofFn (scratchSlice r d 4 d (by omega))).map x₂.regs =
      (multiLimbList r d i).map x.regs :=
    (List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact hfr₂ _ (.inl (by simp; omega))).trans hmap₁
  let e := scratchEmbed r d m hm
  have hcl := (comap_slice_map hm (show 4 + d ≤ m by omega) x₂).trans hmap₁'
  have hcr := (comap_slice_map hm hin x₂).trans
    (hmap₂.trans (List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact hfr₁ _ (.inl (by have := multiLimb_lt r d j l; omega))))
  obtain ⟨z, hz, hzb, hzval, hzm⟩ :=
    hspec (x₂.comap e) (bounded_of_map_eq hcl (hrel.limbs_bounded i))
    (bounded_of_map_eq hcr (hrel.limbs_bounded j)) ((value_of_map_eq hcl).trans (hrel.reg_eq i))
    ((value_of_map_eq hcr).trans (hrel.reg_eq j))
  obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hm hreg hr₂ hz hzm
  have hext := extend_slice_map hm hout z x₂
  obtain ⟨y, h₄, hr₄, hm₄⟩ := copyFromScratch_exec (L := L) (by omega) hr₃ dst hv
    (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans hzval)
  exact ⟨y, (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by omega), hr₄,
    hm₄.trans (hzm.trans (hm₂.trans hm₁))⟩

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

/-- `compileCondMulti` is memory-free and executes within `6 * d + 5` instructions for `2 ≤ w₂`,
preserving `MultiRel` and `mem`. -/
theorem compileCondMulti_execBounded {r d base S w₁ w₂ L : ℕ} (hw₂ : 2 ≤ w₂)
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
           .seq (.op (.copy (multiCondReg r d) (multiScratch r d ⟨4 + 2 * d,
             by dsimp [multiScratchCount]; omega⟩))) <|
           .op (.const (multiOneReg r d) 1)) x y (6 * d + 5) ∧
        MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
        y.regs (multiOneReg r d) = 1 ∧ (y.regs (multiCondReg r d) = 1 ↔ P) := by
    obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, hfr₁⟩ :=
      copyToScratch_exec (L := L) (by omega : 4 + d ≤ _) hrel i
    obtain ⟨x₂, h₂, hr₂, hm₂, hmap₂, hfr₂⟩ :=
      copyToScratch_exec (L := L) (by omega : 4 + d + d ≤ _) hr₁ j
    have hmap₁' : (List.ofFn (scratchSlice r d 4 d (by omega))).map x₂.regs =
        (multiLimbList r d i).map x.regs :=
      (List.map_congr_left fun k hk => by
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
        exact hfr₂ _ (.inl (by simp; omega))).trans hmap₁
    have hmap₂' : (List.ofFn (scratchSlice r d (4 + d) d (by omega))).map x₂.regs =
        (multiLimbList r d j).map x.regs :=
      hmap₂.trans (List.map_congr_left fun k hk => by
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
        exact hfr₁ _ (.inl (by have := multiLimb_lt r d j l; omega)))
    let hm : 2 * d + 5 ≤ 7 * d + 14 := by omega
    have hcl := (comap_slice_map hm (show 4 + d ≤ 2 * d + 5 by omega) x₂).trans hmap₁'
    have hcr := (comap_slice_map hm (show 4 + d + d ≤ 2 * d + 5 by omega) x₂).trans hmap₂'
    obtain ⟨z, hz, hziff, hzm⟩ := hspec _ (bounded_of_map_eq hcl (hrel.limbs_bounded i))
      (bounded_of_map_eq hcr (hrel.limbs_bounded j)) ((value_of_map_eq hcl).trans (hrel.reg_eq i))
      ((value_of_map_eq hcr).trans (hrel.reg_eq j))
    obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hm hreg hr₂ hz hzm
    let y := ((z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).set (multiCondReg r d)
      (z.regs (cmpOut d))).set (multiOneReg r d) 1
    have hc_eq : (z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).regs
        (multiScratch r d ⟨4 + 2 * d, by dsimp [multiScratchCount]; omega⟩) = z.regs (cmpOut d) :=
      (scratchEmbed_injective r d (2 * d + 5) hm).extend_apply z.regs x₂.regs (cmpOut d)
    have h4 : ExecBounded (B := .exact) w₂ L
        (.op (.copy (multiCondReg r d) (multiScratch r d ⟨4 + 2 * d,
          by dsimp [multiScratchCount]; omega⟩)))
        (z.extend (scratchEmbed r d (2 * d + 5) hm) x₂)
        ((z.extend (scratchEmbed r d (2 * d +
          5) hm) x₂).set (multiCondReg r d) (z.regs (cmpOut d))) 1 :=
      hc_eq ▸ ExecBounded.copy
    have h45 := h4.seq (ExecBounded.const (d := multiOneReg r d) (fits_one (by omega)))
    exact ⟨y, (h₁.seq (h₂.seq (h₃.seq h45))).mono (by omega),
      multiRel_frame_ge hr₃ (h45.bounded hr₃.tgt_bounded) (fun k hk => by
        have h1n : k ≠ multiOneReg r d := fun h => by subst h; simp at hk
        have h2n : k ≠ multiCondReg r d := fun h => by subst h; simp at hk
        simp [y, Function.update_of_ne h1n, Function.update_of_ne h2n]) rfl,
      hzm.trans (hm₂.trans hm₁), by simp [y], by
        have hne : multiCondReg r d ≠ multiOneReg r d := by
          simp [Fin.ext_iff, multiCondReg, multiOneReg]
        simpa [y, Function.update_of_ne hne] using hziff⟩
  cases cond with
  | eq i j =>
    exact run (eqCode d) (eqCode_isRegOnlyCode d) i j (src.regs i =
      src.regs j) fun u ha hb hva hvb => by
      obtain ⟨z, hz, _, hiff, hm, _⟩ := eqCode_exec (by omega) d u ha hb
      exact ⟨z, hz.mono (by omega), by simpa [hva, hvb] using hiff, hm⟩
  | lt i j =>
    exact run (ltCode d) (ltCode_isRegOnlyCode d) i j (src.regs i <
      src.regs j) fun u ha hb hva hvb => by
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
  refine ⟨y, by simpa [clearLogical, List.length_ofFn] using hy,
    ⟨hy.bounded hrel.tgt_bounded,
      fun i => by by_cases hi : i = dst <;> simp [hi, fits_zero, hrel.src_regs_lt],
      (hyf _ fun hm => by
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
        have hlt := multiLimb_lt r d dst k
        have hv : (multiLimb r d dst k).val = r * d := congrArg Fin.val hk
        omega).trans hrel.base_eq,
      (hyf _ fun hm => by
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
        have hlt := multiLimb_lt r d dst k
        have hv : (multiLimb r d dst k).val = r * d + 1 := congrArg Fin.val hk
        omega).trans hrel.width_eq,
      fun i => ?_, fun i => ?_, hym ▸ hrel.packed⟩, hym⟩
  · by_cases hi : i = dst
    · subst hi; exact fun a ha => hy0 a ha ▸ Nat.two_pow_pos _
    · exact fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        rw [hyf _ fun hm => by obtain ⟨l, hl⟩ := List.mem_ofFn.mp hm
                               exact multiLimb_ne_of_ne r d (Ne.symm hi) l k hl]
        exact hrel.limbs_bounded i _ ha
  · by_cases hi : i = dst
    · subst hi; simpa using Multiword.value_eq_zero_of_forall hy0
    · simpa [hi] using (value_congr fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        exact hyf _ fun hm => by obtain ⟨l, hl⟩ := List.mem_ofFn.mp hm
                                 exact multiLimb_ne_of_ne r d (Ne.symm hi) l k hl).trans
                                   (hrel.reg_eq i)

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

private theorem compileShiftMulti_execBounded {r d base S w₁ w₂ L : ℕ}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (isLeft : Bool) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) {v : ℕ}
    (hev : (if isLeft then src.regs i <<< src.regs j else src.regs i >>> src.regs j) = v)
    (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ L (compileShiftMulti isLeft dst i j) x y (20 * d + 34) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  have hcap2 := two_pow_le_radix_pow hcap
  obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, _⟩ := copyToScratch_exec (L := L) (by omega : 9 + d ≤ _) hrel j
  let x₂ := x₁.set (multiScratch r d ⟨4, by dsimp [multiScratchCount]; omega⟩) w₁
  have h₂ : ExecBounded (B := .exact) w₂ L
      (.op (.copy (multiScratch r d ⟨4, by dsimp [multiScratchCount]; omega⟩)
        (multiWidthReg r d))) x₁ x₂ 1 :=
    copyEq hr₁.width_eq
  have hr₂ : MultiRel r d base S w₁ w₂ src x₂ :=
    multiRel_frame_ge hr₁ (h₂.bounded hr₁.tgt_bounded)
      (fun k hk => Function.update_of_ne (fun he => by
        have := congrArg Fin.val he; dsimp only at this; omega) _ _) rfl
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  have hmapA := (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) x₂).trans
    ((List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact Function.update_of_ne (fun he => by
        have := congrArg Fin.val he; dsimp only at this; omega) _ _).trans
      hmap₁)
  obtain ⟨za, hza, _, _, hza_out, hzam, _⟩ := assembleSatCode_exec hw₂
    (x₂.comap (scratchEmbed r d _ hmA))
    (by simpa [scratchEmbed, x₂,
      multiScratch] using hr₁.width_eq ▸ hr₁.tgt_bounded.1 (multiWidthReg r d))
    (bounded_of_map_eq hmapA (hrel.limbs_bounded j))
  obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hmA (assembleSatCode_isRegOnlyCode d) hr₂ hza hzam
  set s := min (src.regs j) w₁
  have hs_eq : (za.extend (scratchEmbed r d _ hmA) x₂).regs
      (multiScratch r d ⟨5, by dsimp [multiScratchCount]; omega⟩) = s := by
    change Function.extend (scratchEmbed r d _ hmA) za.regs x₂.regs
      (scratchEmbed r d _ hmA (assembleOut d)) = s
    rw [(scratchEmbed_injective r d _ hmA).extend_apply, hza_out]
    change min (value (radix w₂) _ (List.ofFn fun k : Fin d => ⟨9 + k.val, _⟩)) _ = s
    rw [(value_of_map_eq hmapA).trans (hrel.reg_eq j)]
    simp [scratchEmbed, x₂, multiScratch, s]
  let saveSlot := multiScratch r d ⟨4 + 2 * d + 6, by dsimp [multiScratchCount]; omega⟩
  let x₄ := (za.extend (scratchEmbed r d _ hmA) x₂).set saveSlot s
  have h₄ : ExecBounded (B := .exact) w₂ L
      (.op (.copy saveSlot (multiScratch r d ⟨5, by dsimp [multiScratchCount]; omega⟩)))
      (za.extend (scratchEmbed r d _ hmA) x₂) x₄ 1 := copyEq hs_eq
  have hr₄ := multiRel_frame_ge hr₃ (h₄.bounded hr₃.tgt_bounded)
    (fun k hk => Function.update_of_ne (fun he => by
      have := congrArg Fin.val he; simp only [saveSlot] at this; omega) _ _) rfl
  obtain ⟨x₅, h₅, hr₅, hm₅, hmap₅, hfr₅⟩ := copyToScratch_exec (L := L) (by omega : 4 + d ≤ _) hr₄ i
  have hx₅s : x₅.regs saveSlot = s :=
    (hfr₅ saveSlot (.inr (by simp [saveSlot]; omega))).trans (by simp [x₄])
  let x₆ := x₅.set (multiScratch r d ⟨4 + d, by dsimp [multiScratchCount]; omega⟩) s
  have h₆ : ExecBounded (B := .exact) w₂ L
      (.op (.copy (multiScratch r d ⟨4 + d, by dsimp [multiScratchCount]; omega⟩) saveSlot))
      x₅ x₆ 1 := copyEq hx₅s
  have hr₆ := multiRel_frame_ge hr₅ (h₆.bounded hr₅.tgt_bounded)
    (fun k hk => Function.update_of_ne (fun he => by
      have := congrArg Fin.val he; dsimp only at this; omega) _ _) rfl
  have hmapI : ∀ m (hm : m ≤ 7 * d + 14) (hi : 4 + d ≤ m),
      (List.ofFn fun k : Fin d => (⟨4 + k.val, by omega⟩ : Fin m)).map
        (x₆.comap (scratchEmbed r d m hm)).regs = (multiLimbList r d i).map x₄.regs :=
          fun m hm hi =>
    (comap_slice_map hm hi x₆).trans ((List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact Function.update_of_ne (fun he => by
        have := congrArg Fin.val he; dsimp only at this; omega) _ _).trans
      hmap₅)
  have hsfit : Fits w₂ s :=
    (hrel.width_eq ▸ hrel.tgt_bounded.1 (multiWidthReg r d)).of_le (Nat.min_le_right _ _)
  have hmem6 : x₆.mem = x.mem := hm₅.trans (hzam.trans hm₁)
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hev
    let hmR : 2 * d + 5 ≤ 7 * d + 14 := by omega
    have hmi := hmapI _ hmR (by omega)
    obtain ⟨zs, hzs, hzsb, hzsval, hzsm, _⟩ :=
      shiftRightCode_exec hw₂ d (x₆.comap (scratchEmbed r d _ hmR))
      (bounded_of_map_eq hmi (hr₄.limbs_bounded i)) (by simpa [scratchEmbed, x₆,
        multiScratch] using hsfit)
    obtain ⟨h₇, hr₇⟩ :=
      execScratchRegOnly (L := L) hmR (shiftRightCode_isRegOnlyCode d) hr₆ hzs hzsm
    have hsh_eq : src.regs i >>> s = v := by
      rw [← hev]; simp only [s, Nat.shiftRight_eq_div_pow]
      rcases le_or_gt (src.regs j) w₁ with hle | hgt
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right hgt.le, Nat.div_eq_of_lt (hrel.src_regs_lt i),
          Nat.div_eq_of_lt ((hrel.src_regs_lt i).trans (Nat.pow_lt_pow_right Nat.one_lt_two hgt))]
    have hext := extend_slice_map hmR (show 4 + d + 1 + d ≤ 2 * d + 5 by omega) zs x₆
    obtain ⟨y, h₈, hr₈, hm₈⟩ := copyFromScratch_exec (L := L) (by omega) hr₇ dst hv
      (bounded_of_map_eq hext hzsb)
      (by simpa [shrIn, shrAmt, registers, (value_of_map_eq hmi).trans (hr₄.reg_eq i), x₆,
        scratchEmbed, multiScratch, hsh_eq] using (value_of_map_eq hext).trans hzsval)
    exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| h₄.seq <| h₅.seq <| h₆.seq <| h₇.seq h₈).mono
      (by omega), hr₈, hm₈.trans (hzsm.trans hmem6)⟩
  · simp only [↓reduceIte] at hev
    let hmL : 2 * d + 6 ≤ 7 * d + 14 := by omega
    have hmi := hmapI _ hmL (by omega)
    obtain ⟨zs, hzs, hzsb, _, hzo, hzsval, hzsm, _⟩ :=
      shiftLeftCode_exec hw₂ d (x₆.comap (scratchEmbed r d _ hmL))
        (bounded_of_map_eq hmi (hr₄.limbs_bounded i)) (by simpa [scratchEmbed, x₆,
          multiScratch] using hsfit)
    obtain ⟨h₇, hr₇⟩ := execScratchRegOnly (L := L) hmL (shiftLeftCode_isRegOnlyCode d) hr₆ hzs hzsm
    have hsh_eq : src.regs i <<< s = v := by
      rw [← hev]; simp only [s, Nat.shiftLeft_eq]
      rcases Nat.eq_zero_or_pos (src.regs i) with hi0 | hipos
      · simp [hi0]
      · have hle : 2 ^ src.regs j ≤ v := by
          rw [← hev, Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_left _ hipos
        rw [Nat.min_eq_left (hv.lt_of_pow_le hle).le]
    have hval_in : value (radix w₂) (x₆.comap (scratchEmbed r d _ hmL)) (shlIn d) = src.regs i :=
      (value_of_map_eq hmi).trans (hr₄.reg_eq i)
    have hnoov : zs.regs (shlOverflow d) = 0 :=
      hzo.mpr (by simpa [hval_in, x₆, scratchEmbed, multiScratch,
        hsh_eq] using lt_of_lt_of_le hv hcap2)
    have hext := extend_slice_map hmL (show 4 + d + 1 + d ≤ 2 * d + 6 by omega) zs x₆
    obtain ⟨y, h₈, hr₈, hm₈⟩ := copyFromScratch_exec (L := L) (by omega) hr₇ dst hv
      (bounded_of_map_eq hext hzsb)
      (by simpa [hval_in, x₆, scratchEmbed, multiScratch, hsh_eq] using
        (value_of_map_eq hext).trans (hzsval hnoov))
    exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| h₄.seq <| h₅.seq <| h₆.seq <| h₇.seq h₈).mono
      (by omega), hr₈, hm₈.trans (hzsm.trans hmem6)⟩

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
      (hpos : 0 <
        src.regs j) (hveq : (if isMod then src.regs i % src.regs j else src.regs i / src.regs j) =
        v) :
      ∃ y, ExecBounded w₂ L (runBinaryLimb (by dsimp [divModRegs]; omega) outOff
          (by dsimp [divModRegs, outOff]; split_ifs <;> omega) (divModCode d d) dst i j)
          z y (divModSteps d d + 3 * d + 3) ∧
        MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = z.mem := by
    refine runBinaryLimb_exec (by dsimp [divModRegs]; omega) (by dsimp [divModRegs]; omega)
      (by dsimp [divModRegs, outOff]; split_ifs <;> omega) (divModCode_isRegOnlyCode d d)
      dst i j hrz hv fun u ha hb hva hvb => ?_
    obtain ⟨q, hq, hqb, hrb, hqv, hrv, hqm, _⟩ := divModCode_exec hw₂ d d u ha hb (hvb ▸ hpos)
    cases isMod
    · have hql : divModQuot d d = List.ofFn fun k : Fin d =>
        ⟨outOff + k.val, by dsimp [divModRegs, outOff]; omega⟩ := by
        apply List.ext_getElem <;> simp [divModQuot, registers, outOff]; omega
      have hdv : value (radix w₂) u (divModDividend d d) = src.regs i := hva
      have hds : value (radix w₂) u (divModDivisor d d) = src.regs j := hvb
      exact ⟨q, hq, hql ▸ hqb, by rw [← hql, hqv, hdv, hds]; simpa using hveq, hqm⟩
    · have hrl : divModRem d d = List.ofFn fun k : Fin d =>
        ⟨outOff + k.val, by dsimp [divModRegs, outOff]; omega⟩ := by
        apply List.ext_getElem <;> simp [divModRem, registers, outOff]; omega
      have hdv : value (radix w₂) u (divModDividend d d) = src.regs i := hva
      have hds : value (radix w₂) u (divModDivisor d d) = src.regs j := hvb
      exact ⟨q, hq, hrl ▸ hrb, by rw [← hrl, hrv, hdv, hds]; simpa using hveq, hqm⟩
  cases isExact
  · simp only [evalWordBin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
    obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, _⟩ := copyToScratch_exec (L := L) (by omega : 4 + d ≤ _) hrel j
    let hmZ : d + 5 ≤ 7 * d + 14 := by omega
    have hmz := (comap_slice_map hmZ (show 4 + d ≤ d + 5 by omega) x₁).trans hmap₁
    obtain ⟨zz, hzz, _, hziff, hzzm, _⟩ := isZeroCode_exec (Nat.le_of_succ_le hw₂) d
      (x₁.comap (scratchEmbed r d _ hmZ))
    obtain ⟨h₂, hr₂⟩ := execScratchRegOnly (L := L) hmZ (isZeroCode_isRegOnlyCode d) hr₁ hzz hzzm
    let x₃ := (zz.extend (scratchEmbed r d _ hmZ) x₁).set (multiOneReg r d) 1
    have h₃ : ExecBounded (B := .exact) w₂ L (.op (.const (multiOneReg r d) 1)) _ x₃ 1 :=
      ExecBounded.const (fits_one (by omega))
    have hr₃ := multiRel_frame_ge hr₂ (h₃.bounded hr₂.tgt_bounded)
      (fun k hk => Function.update_of_ne (fun he => by
        have := congrArg Fin.val he; dsimp only at this; omega) _ _) rfl
    have hflag : x₃.regs (multiScratch r d ⟨4 + d, by dsimp [multiScratchCount]; omega⟩) = 1 ↔
      src.regs j = 0 := by
      have he := (scratchEmbed_injective r d _ hmZ).extend_apply zz.regs x₁.regs (isZeroOut d)
      have hne : multiScratch r d ⟨4 + d, by dsimp [multiScratchCount]; omega⟩ ≠ multiOneReg r d :=
        fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hxin : isZeroIn d = List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩ := rfl
      rw [show x₃.regs _ = zz.regs (isZeroOut d) from (Function.update_of_ne hne _ _).trans he,
        hziff, hxin, (value_of_map_eq hmz).trans (hrel.reg_eq j)]
    have hmem3 : x₃.mem = x.mem := hzzm.trans hm₁
    have hx3_1 : x₃.regs (multiOneReg r d) = 1 := by simp [x₃]
    by_cases hj0 : src.regs j = 0
    · cases isMod
      · have hv0 : v = 0 := by simpa [hj0] using hev.symm
        obtain ⟨y, hy, hry, hym⟩ := clearLogical_exec (L := L) hr₃ dst
        have hcond : Cond.Holds (.eq (multiScratch r d ⟨4 + d, by dsimp [multiScratchCount]; omega⟩)
            (multiOneReg r d)) x₃ := by simp [Cond.Holds, hx3_1, hflag.mpr hj0]
        exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| ExecBounded.branch_pos hcond hy).mono
          (by omega), hv0 ▸ hry, hym.trans hmem3⟩
      · have hvi : v = src.regs i := by simpa [hj0] using hev.symm
        obtain ⟨u, hu, hru, hmu, hmapu, _⟩ :=
          copyToScratch_exec (L := L) (by omega : 4 + d ≤ _) hr₃ i
        obtain ⟨y, hy, hry, hym⟩ := copyFromScratch_exec (L := L) (by omega : 4 + d ≤ _) hru dst hv
          (bounded_of_map_eq hmapu (hr₃.limbs_bounded i))
          (((value_of_map_eq hmapu).trans (hr₃.reg_eq i)).trans hvi.symm)
        have hcond : Cond.Holds (.eq (multiScratch r d ⟨4 + d, by dsimp [multiScratchCount]; omega⟩)
            (multiOneReg r d)) x₃ := by simp [Cond.Holds, hx3_1, hflag.mpr hj0]
        exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| ExecBounded.branch_pos hcond (hu.seq hy)).mono
          (by omega), hry, hym.trans (hmu.trans hmem3)⟩
    · obtain ⟨y, hy, hry, hym⟩ :=
        hdiv hr₃ (Nat.pos_of_ne_zero hj0) (by cases isMod <;> simpa using hev)
      have hcond : ¬Cond.Holds (.eq (multiScratch r d ⟨4 + d, by dsimp [multiScratchCount]; omega⟩)
          (multiOneReg r d)) x₃ := by simp [Cond.Holds, hx3_1, mt hflag.mp hj0]
      exact ⟨y, (h₁.seq <| h₂.seq <| h₃.seq <| ExecBounded.branch_neg hcond hy).mono
        (by omega), hry, hym.trans hmem3⟩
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
  have hsim {T : ℕ} (hT : T ≤ divModSteps d d + 16 * d + 26)
      (h : ∃ y, ExecBounded w₂ L (compileBinMulti isExact f dst i j) x y (T + 3 * d + 3) ∧
        MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem) :
      ∃ y, ExecBounded w₂ L (compileBinMulti isExact f dst i j) x y (divModSteps d d + 19 * d +
        29) ∧
        MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem :=
    h.imp fun _ ⟨a, b, c⟩ => ⟨a.mono (by omega), b, c⟩
  cases f with
  | add =>
    have hv' : src.regs i + src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
    refine hsim (T := 4 * d + 7) (by dsimp only [divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega)
      (runBinaryLimb_exec (by omega) (by omega) (by omega)
        (addCode_isRegOnlyCode d) dst i j hrel hv fun u ha hb hva hvb => ?_)
    obtain ⟨z, hz, hzb, _, heq, hzm, _⟩ := addCode_exec hw₂ d u ha hb
    change value (radix w₂) z _ + _ * radix w₂ ^ d =
      value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, _⟩) +
      value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, _⟩) at heq
    rw [hva, hvb, hv'] at heq
    have hc0 : z.regs (binFlagBit d) = 0 := by
      by_contra hne
      have := Nat.le_mul_of_pos_left (radix w₂ ^ d) (Nat.pos_of_ne_zero hne)
      exact absurd (lt_of_lt_of_le hv hcap2) (by omega)
    rw [hc0, zero_mul, add_zero] at heq
    exact ⟨z, hz, hzb, heq, hzm⟩
  | sub =>
    cases isExact
    · have hv' : src.regs i - src.regs j = v := by simpa [evalWordBin] using hev
      refine hsim (T :=
        7 * d + 10) (by dsimp only [divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega)
        (runBinaryLimb_exec (by omega) (by omega) (by omega)
          (truncSubCode_isRegOnlyCode d) dst i j hrel hv fun u ha hb hva hvb => ?_)
      obtain ⟨z, hz, hzb, _, _, heq, hzm, _⟩ := truncSubCode_exec hw₂ d u ha hb
      change value (radix w₂) z (List.ofFn fun k : Fin d => ⟨4 + 2 * d + k.val, _⟩) =
        value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, _⟩) -
        value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, _⟩) at heq
      exact ⟨z, hz, hzb, by rw [heq, hva, hvb, hv'], hzm⟩
    · simp only [evalWordBin, ↓reduceIte, BinOp.evalExact, Option.ite_none_right_eq_some,
        Option.some.injEq] at hev
      refine hsim (T :=
        6 * d + 8) (by dsimp only [divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega)
        (runBinaryLimb_exec (by omega) (by omega) (by omega)
          (subCode_isRegOnlyCode d) dst i j hrel hv fun u ha hb hva hvb => ?_)
      obtain ⟨z, hz, hzb, _, hiff, heq, hzm, _⟩ := subCode_exec hw₂ d u ha hb
      change z.regs (binFlagBit d) = 0 ↔
        value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, _⟩) ≤
        value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, _⟩) at hiff
      rw [hva, hvb] at hiff
      have hbit : z.regs (binFlagBit d) = 0 := hiff.mpr (by omega)
      change value (radix w₂) z (List.ofFn fun k : Fin d => ⟨4 + 2 * d + k.val, _⟩) +
          value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, _⟩) =
        value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, _⟩) +
          z.regs (binFlagBit d) * radix w₂ ^ d at heq
      rw [hbit] at heq
      simp only [Nat.zero_mul, Nat.add_zero, hva, hvb] at heq
      exact ⟨z, hz, hzb, by omega, hzm⟩
  | mul =>
    have hv' : src.regs i * src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
    have hstep : d * (5 * d + 2) + d + 5 ≤ divModSteps d d + 16 * d + 26 := by
      dsimp only [divModSteps]; nlinarith
    refine hsim (T := d * (5 * d + 2) + d + 5) hstep
      (runBinaryLimb_exec (by omega) (by omega) (by omega)
        (mulCode_isRegOnlyCode d d) dst i j hrel hv fun u ha hb hva hvb => ?_)
    obtain ⟨z, hz, hzb, heq, hzm, _⟩ := mulCode_exec hw₂ d d u ha hb
    have hsplit : outputRegs d d = (List.ofFn fun k : Fin d => ⟨4 + 2 * d + k.val, by omega⟩) ++
        (outputRegs d d).drop d := by
      have : (outputRegs d d).take d = List.ofFn fun k : Fin d => ⟨4 + 2 * d + k.val, by omega⟩ :=
        by
        apply List.ext_getElem <;> simp [outputRegs, registers]; omega
      rw [← this, List.take_append_drop]
    rw [hsplit, value_append, List.length_ofFn] at heq
    change _ = value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, _⟩) *
      value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, _⟩) at heq
    rw [hva, hvb, hv'] at heq
    have hhi0 : value (radix w₂) z ((outputRegs d d).drop d) = 0 := by
      by_contra hne
      have := Nat.le_mul_of_pos_right (radix w₂ ^ d) (Nat.pos_of_ne_zero hne)
      exact absurd (lt_of_lt_of_le hv hcap2) (by omega)
    rw [hhi0, mul_zero, add_zero] at heq
    exact ⟨z, hz, fun k hk => hzb k (hsplit ▸ List.mem_append_left _ hk), heq, hzm⟩
  | div =>
    exact (compileDivModMulti_execBounded hw₂ isExact false dst i j hrel hev hv).imp
      fun _ ⟨a, b, c⟩ => ⟨a.mono (by omega), b, c⟩
  | mod =>
    exact (compileDivModMulti_execBounded hw₂ isExact true dst i j hrel hev hv).imp
      fun _ ⟨a, b, c⟩ => ⟨a.mono (by omega), b, c⟩
  | and | or | xor =>
    let hbit (op : BinOp) (hsup : Multiword.Bitwise.Supported op)
        (hev' : evalWordBin isExact op (src.regs i) (src.regs j) = some v) :
        ∃ y, ExecBounded w₂ L (runBinaryLimb (by omega) (4 + 2 * d) (by omega)
            (bitwiseCode op d) dst i j) x y (divModSteps d d + 19 * d + 29) ∧
          MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
      have hv' : op.eval (src.regs i) (src.regs j) = v := by
        cases op <;> simp [Multiword.Bitwise.Supported] at hsup <;>
          cases isExact <;> simpa [evalWordBin, BinOp.eval] using hev'
      refine (runBinaryLimb_exec (T := d) (by omega) (by omega) (by omega)
        (bitwiseCode_isRegOnlyCode op d) dst i j hrel hv fun u ha hb hva hvb => ?_).imp
        fun _ ⟨a, b, c⟩ =>
          ⟨a.mono (by dsimp only [divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega),
          b, c⟩
      obtain ⟨z, hz, hzb, heq, hzm, _⟩ := bitwiseCode_exec hsup d u ha hb
      exact ⟨z, hz, hzb, heq.trans (by
        rw [show value (radix w₂) u (bitwiseLeft d) = src.regs i from hva,
          show value (radix w₂) u (bitwiseRight d) = src.regs j from hvb]; exact hv'), hzm⟩
    first
      | exact hbit .and (by simp [Multiword.Bitwise.Supported]) hev
      | exact hbit .or (by simp [Multiword.Bitwise.Supported]) hev
      | exact hbit .xor (by simp [Multiword.Bitwise.Supported]) hev
  | shiftLeft =>
    have hv' : src.regs i <<< src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
    exact (compileShiftMulti_execBounded hw₂ hcap true dst i j hrel (by simpa using hv') hv).imp
      fun _ ⟨a, b, c⟩ =>
        ⟨a.mono (by dsimp only [divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega),
        b, c⟩
  | shiftRight =>
    have hv' : src.regs i >>> src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
    exact (compileShiftMulti_execBounded hw₂ hcap false dst i j hrel (by simpa using hv') hv).imp
      fun _ ⟨a, b, c⟩ =>
        ⟨a.mono (by dsimp only [divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega),
        b, c⟩

private theorem setupAddrMulti_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (a : Fin r) {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (hidx : src.regs a < S) :
    let L := base + packedWords S w₁ w₂
    ∃ u, ExecBounded w₂ L (setupAddrMulti r d a) x u (10 * d + 19) ∧
      MultiRel r d base S w₁ w₂ src u ∧ u.mem = x.mem ∧
      u.regs (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩) = base ∧
      u.regs (multiScratch r d ⟨1, by dsimp [multiScratchCount]; omega⟩) = src.regs a ∧
      u.regs (multiScratch r d ⟨10, by dsimp [multiScratchCount]; omega⟩) = w₁ := by
  let L := base + packedWords S w₁ w₂
  obtain ⟨x₁, h₁, hr₁, hm₁, hmap₁, _⟩ := copyToScratch_exec (L := L) (by omega : 9 + d ≤ _) hrel a
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  have hma := (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) x₁).trans hmap₁
  obtain ⟨z, hz, _, _, hzout, hzm, _⟩ := assembleLimbsCode_exec hw₂
    (x₁.comap (scratchEmbed r d _ hmA)) (bounded_of_map_eq hma (hrel.limbs_bounded a))
  obtain ⟨h₂, hr₂⟩ := execScratchRegOnly (L := L) hmA (assembleLimbsCode_isRegOnlyCode d) hr₁ hz hzm
  have ha_fit : Fits w₂ (src.regs a) := fits_idx_of_packed (by omega) (hrel.src_regs_lt a) hidx hfit
  have hval : (z.extend (scratchEmbed r d _ hmA) x₁).regs
      (multiScratch r d ⟨5, by dsimp [multiScratchCount]; omega⟩) = src.regs a := by
    change Function.extend (scratchEmbed r d _ hmA) z.regs x₁.regs
      (scratchEmbed r d _ hmA (assembleOut d)) = src.regs a
    have ha_le : src.regs a ≤ 2 ^ w₂ - 1 := by unfold Fits at ha_fit; omega
    rw [(scratchEmbed_injective r d _ hmA).extend_apply, hzout]
    change min (value (radix w₂) _ (List.ofFn fun k : Fin d => ⟨9 + k.val, _⟩)) _ = src.regs a
    rw [(value_of_map_eq hma).trans (hrel.reg_eq a), Nat.min_eq_left ha_le]
  let u0 := z.extend (scratchEmbed r d _ hmA) x₁
  let u1 := u0.set (multiScratch r d ⟨1, by dsimp [multiScratchCount]; omega⟩) (src.regs a)
  let u2 := u1.set (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩) base
  let u := u2.set (multiScratch r d ⟨10, by dsimp [multiScratchCount]; omega⟩) w₁
  have h3a : ExecBounded (B := .exact) w₂ L
      (.op (.copy (multiScratch r d ⟨1, by dsimp [multiScratchCount]; omega⟩)
        (multiScratch r d ⟨5, by dsimp [multiScratchCount]; omega⟩))) u0 u1 1 :=
    copyEq hval
  have h3b : ExecBounded (B := .exact) w₂ L
      (.op (.copy (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩)
        (multiBaseReg r d))) u1 u2 1 :=
    copyEq ((Function.update_of_ne (fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega) _ _).trans
      hr₂.base_eq)
  have h3c : ExecBounded (B := .exact) w₂ L
      (.op (.copy (multiScratch r d ⟨10, by dsimp [multiScratchCount]; omega⟩)
        (multiWidthReg r d))) u2 u 1 :=
    copyEq ((Function.update_of_ne (fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega) _ _).trans
      ((Function.update_of_ne (fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega) _ _).trans
        hr₂.width_eq))
  have h₃ := h3a.seq (h3b.seq h3c)
  have hneU : ∀ k : Fin (multiRegs r d), k.val < r * d + 2 → u.regs k = u0.regs k := fun k hk => by
    have h10 : k ≠ multiScratch r d ⟨10, by dsimp [multiScratchCount]; omega⟩ := fun h => by
      have : k.val = r * d + 4 + 10 := congrArg Fin.val h; omega
    have h0 : k ≠ multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩ := fun h => by
      have : k.val = r * d + 4 + 0 := congrArg Fin.val h; omega
    have h1' : k ≠ multiScratch r d ⟨1, by dsimp [multiScratchCount]; omega⟩ := fun h => by
      have : k.val = r * d + 4 + 1 := congrArg Fin.val h; omega
    simp only [u, u2, u1, Data.set_regs, Function.update_of_ne h10, Function.update_of_ne h0,
      Function.update_of_ne h1']
  exact ⟨u, (h₁.seq <| h₂.seq <| h3a.seq <| h3b.seq h3c).mono (by omega),
    multiRel_frame_ge hr₂ (h₃.bounded hr₂.tgt_bounded) hneU rfl,
    hzm.trans hm₁,
    (Function.update_of_ne (by simp [Fin.ext_iff, multiScratch]) _ _).trans (by simp [u2]),
    (Function.update_of_ne (by simp [Fin.ext_iff, multiScratch]) _ _).trans
      ((Function.update_of_ne (by simp [Fin.ext_iff, multiScratch]) _ _).trans (by simp [u1])),
    by simp [u]⟩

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
  cases o with
  | const dst v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    let hm : d + 5 ≤ 7 * d + 14 := by omega
    obtain ⟨z, hz, hzb, hzval, hzm⟩ := loadConstCode_exec hw₂ d v (lt_of_lt_of_le hv hcap2)
      (tgt.comap (scratchEmbed r d _ hm))
    obtain ⟨h₁, hr₁⟩ := execScratchRegOnly (L := L) hm (loadConstCode_isRegOnlyCode d v) hrel hz hzm
    have hext := extend_slice_map hm (show 5 + d ≤ d + 5 by omega) z tgt
    obtain ⟨y, h₂, hr₂, hm₂⟩ := copyFromScratch_exec (L := L) (by omega) hr₁ dst hv
      (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans hzval)
    simp only [maxConstBits] at hbits
    exact ⟨y, (h₁.seq h₂).mono (by dsimp only [multiStepFactor, divModSteps, d]; nlinarith), hr₂,
      fun addr _ => congrFun (hm₂.trans hzm) addr⟩
  | copy dst s =>
    cases he
    obtain ⟨u, hu, hru, hmu, hmap, _⟩ := copyToScratch_exec (L := L) (by omega : 4 + d ≤ _) hrel s
    obtain ⟨y, hy, hry, hym⟩ :=
      copyFromScratch_exec (L := L) (by omega) hru dst (hrel.src_regs_lt s)
      (bounded_of_map_eq hmap (hrel.limbs_bounded s)) ((value_of_map_eq hmap).trans (hrel.reg_eq s))
    exact ⟨y, (hu.seq hy).mono (by dsimp only [multiStepFactor, divModSteps, d]; omega), hry,
      fun addr _ => congrFun (hym.trans hmu) addr⟩
  | alu f dst args =>
    obtain ⟨v, hv_int, hv, rfl⟩ := Op.eval_alu_eq_some.mp he
    have hwidth : ∀ (b : Bool) (a' : Fin StandardOp.width.arity → Fin r), w₁ = v →
        ∃ y, ExecBounded w₂ L (compileStandardOpMulti b .width dst a') tgt y
            (multiStepFactor C maxBits) ∧
          MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
            by
      rintro b a' rfl
      let u := tgt.set (multiScratch r d ⟨4, by dsimp [multiScratchCount]; omega⟩) w₁
      have h₁ : ExecBounded (B := .exact) w₂ L
          (.op (.copy (multiScratch r d ⟨4, by dsimp [multiScratchCount]; omega⟩)
            (multiWidthReg r d))) tgt u 1 := copyEq hrel.width_eq
      have hru := multiRel_frame_ge hrel (h₁.bounded hrel.tgt_bounded)
        (fun k hk => Function.update_of_ne (fun h => by
          have : k.val = r * (3 * C) + 4 + 4 := congrArg Fin.val h; omega) _ _) rfl
      let hm : d + 5 ≤ 7 * d + 14 := by omega
      obtain ⟨z, hz, hzb, hzval, hzm, _⟩ :=
        splitWordCode_exec hw₂ d (u.comap (scratchEmbed r d _ hm))
        (by simpa [scratchEmbed, u,
          multiScratch] using hrel.width_eq ▸ hrel.tgt_bounded.1 (multiWidthReg r d))
      obtain ⟨h₂, hr₂⟩ := execScratchRegOnly (L := L) hm (splitWordCode_isRegOnlyCode d) hru hz hzm
      have hext := extend_slice_map hm (show 5 + d ≤ d + 5 by omega) z u
      have hmod_w : w₁ % radix w₂ ^ d = w₁ := Nat.mod_eq_of_lt (lt_of_lt_of_le (fits_self w₁) hcap2)
      obtain ⟨y, h₃, hr₃, hm₃⟩ := copyFromScratch_exec (L := L) (by omega) hr₂ dst hv
        (bounded_of_map_eq hext hzb)
        (by simpa [scratchEmbed, u, multiScratch, hmod_w] using (value_of_map_eq hext).trans hzval)
      exact ⟨y, (h₁.seq (h₂.seq h₃)).mono
        (by dsimp only [multiStepFactor, divModSteps, d]; rw [Nat.add_mul, Nat.mul_add]; omega),
          hr₃,
        fun addr _ => congrFun (hm₃.trans hzm) addr⟩
    cases isExact with
    | false =>
      cases f with
      | width => exact hwidth false args (Option.some.inj hv_int)
      | bin f =>
        exact (compileBinMulti_execBounded (L := L) hw₂ hcap false f dst (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp
          fun _ ⟨hy, hr, hm⟩ => ⟨hy.mono (by dsimp only [multiStepFactor, d]; omega), hr,
            fun addr _ => congrFun hm addr⟩
    | true =>
      cases f with
      | width => exact hwidth true args (Option.some.inj hv_int)
      | bin f =>
        exact (compileBinMulti_execBounded (L := L) hw₂ hcap true f dst (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp
          fun _ ⟨hy, hr, hm⟩ => ⟨hy.mono (by dsimp only [multiStepFactor, d]; omega), hr,
            fun addr _ => congrFun hm addr⟩
  | load dst a =>
    cases he
    obtain ⟨u, hu, hru, hmu, hu0, hu1, hu10⟩ := setupAddrMulti_exec hw₂ hfit a hrel hb
    let hm : 14 + d ≤ 7 * d + 14 := by omega
    obtain ⟨z, hz, hzm, _, _, _, hzb, hzval⟩ := readWordLimbsCode_execBounded (d := d)
      (x := u.comap (scratchEmbed r d _ hm)) hw₂ hcap hb hfit
      ⟨fun k => hru.tgt_bounded.1 _, hru.tgt_bounded.2⟩ hu0 hu1 hu10
    have h₂ := hz.rename (scratchEmbed_injective r d _ hm)
    have hr₂ := multiRel_frame_ge hru (h₂.bounded hru.tgt_bounded) (fun k hk =>
      Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => by
        have : r * (3 * C) + 4 + l.val = k.val := congrArg Fin.val hl; omega) hzm
    have hext := extend_slice_map hm (show 14 + d ≤ 14 + d by omega) z u
    have hv_eq : value (radix w₂) z (limbRegs d) = src.mem (src.regs a) :=
      hzval.trans (by simpa [hmu] using hrel.packed.read_eq _ hb)
    have hv_fit : Fits w₁ (src.mem (src.regs a)) :=
      hrel.packed.read_eq _ hb ▸ readWord_lt base w₁ w₂ tgt.mem (src.regs a)
    obtain ⟨y, h₃, hr₃, hm₃⟩ := copyFromScratch_exec (L := L) (by omega) hr₂ dst hv_fit
      (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans hv_eq)
    exact ⟨y, (hu.seq (h₂.seq h₃)).mono
      (by dsimp only [multiStepFactor, divModSteps, d]; rw [Nat.add_mul, Nat.mul_add]; omega), hr₃,
      fun addr _ => congrFun (hm₃.trans (hzm.trans hmu)) addr⟩
  | store a s =>
    cases he
    obtain ⟨u, hu, hru, hmu, hu0, hu1, hu10⟩ := setupAddrMulti_exec hw₂ hfit a hrel hb
    obtain ⟨v, hv, hrv, hmv, hmap, hfrv⟩ :=
      copyToScratch_exec (L := L) (by omega : 14 + d ≤ _) hru s
    let hm : 14 + d ≤ 7 * d + 14 := by omega
    have hms := (comap_slice_map hm (show 14 + d ≤ 14 + d by omega) v).trans hmap
    obtain ⟨z, hz, hzm, _⟩ := writeWordLimbsCode_execBounded (d := d)
      (x := v.comap (scratchEmbed r d _ hm)) hw₂ hcap hb hfit
      ⟨fun k => hrv.tgt_bounded.1 _,
        hrv.tgt_bounded.2⟩ (bounded_of_map_eq hms (hru.limbs_bounded s))
      ((hfrv _ (.inl (by simp))).trans hu0)
      ((hfrv _ (.inl (by simp))).trans hu1)
      ((hfrv _ (.inl (by simp))).trans hu10)
    have h₂ := hz.rename (scratchEmbed_injective r d _ hm)
    have hlim : limbRegs d = List.ofFn fun k : Fin d => ⟨14 + k.val, by omega⟩ := rfl
    have hwm : z.mem = writeWord base w₁ w₂ tgt.mem (src.regs a) (src.regs s) := by
      rw [hzm, Data.comap_mem, hmv, hmu, hlim, (value_of_map_eq hms).trans (hru.reg_eq s)]
    have hr₂ : MultiRel r d base S w₁ w₂ (src.write (src.regs a) (src.regs s))
        (z.extend (scratchEmbed r d _ hm) v) :=
      { tgt_bounded := h₂.bounded hrv.tgt_bounded
        src_regs_lt := hrv.src_regs_lt
        base_eq := (Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => by
          have : r * (3 * C) + 4 + l.val = r * (3 * C) :=
            congrArg Fin.val hl; omega).trans hrv.base_eq
        width_eq := (Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => by
          have : r * (3 * C) + 4 + l.val = r * (3 * C) + 1 :=
            congrArg Fin.val hl; omega).trans hrv.width_eq
        limbs_bounded := fun i k hk => by
          obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hk
          have hlt : (multiLimb r (3 * C) i m).val < r * (3 * C) := multiLimb_lt r (3 * C) i m
          change (Function.extend _ _ _ (multiLimb r (3 * C) i m)) < radix w₂
          rw [Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => by
            have : r * (3 * C) + 4 + l.val = (multiLimb r (3 * C) i m).val := congrArg Fin.val hl
            omega]
          exact hrv.limbs_bounded i _ hk
        reg_eq := fun i => (value_congr fun k hk => by
          obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hk
          have hlt : (multiLimb r (3 * C) i m).val < r * (3 * C) := multiLimb_lt r (3 * C) i m
          exact Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => by
            have : r * (3 * C) + 4 + l.val = (multiLimb r (3 * C) i m).val := congrArg Fin.val hl
            omega).trans (hrv.reg_eq i)
        packed := hwm ▸ hrel.packed.write (by omega) hb (hrel.src_regs_lt s) }
    exact ⟨_, (hu.seq (hv.seq h₂)).mono
      (by dsimp only [multiStepFactor, divModSteps, d]; rw [Nat.add_mul, Nat.mul_add]; omega),
      hr₂, fun addr ha => hwm ▸ writeWord_outside (by omega) tgt.mem hb (src.regs s) (.inl ha)⟩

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
    (∀ t body, c = .loop t body → ∀ tgt, MultiRel r d base S w₁ w₂ src tgt →
      tgt.regs (multiOneReg r d) = 1 → (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds src) →
      ∃ y m, m + (6 * d + 5) ≤ K * n ∧
        ExecBoundedExact w₂ L (.loop (.eq (multiCondReg r d) (multiOneReg r d))
          (.seq (cc body) (compileCondMulti r d t))) tgt y m ∧
        MultiRel r d base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr) ∧
    (∀ t body, c = .loopUntil t body → ∀ tgt, MultiRel r d base S w₁ w₂ src tgt →
      tgt.regs (multiOneReg r d) = 1 → (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds src) →
      ∃ y m, m + (6 * d + 5) ≤ K * n ∧
        ExecBoundedExact w₂ L (.loopUntil (.eq (multiCondReg r d) (multiOneReg r d))
          (.seq (cc body) (compileCondMulti r d t))) tgt y m ∧
        MultiRel r d base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr) := by
  let K := multiStepFactor C maxBits
  let d := 3 * C
  have hKc : 6 * d + 7 ≤ K := by
    dsimp only [K, multiStepFactor, divModSteps, d]; rw [Nat.add_mul, Nat.mul_add]; omega
  induction h with
  | skip =>
    exact ⟨fun tgt hr => ⟨tgt, ExecBoundedExact.skip.within, hr, fun _ _ => rfl⟩, nofun, nofun⟩
  | op hb ho =>
    exact ⟨fun tgt hr => by simpa [Nat.mul_one] using
      compileOpMulti_execBounded hw₂ hC hfit hbits hr hb ho, nofun, nofun⟩
  | seq _ _ ih₁ ih₂ =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, nofun, nofun⟩
    obtain ⟨u, hu, hru, hmu⟩ := (ih₁ hbits.1).1 tgt hr
    obtain ⟨y, hy, hry, hmy⟩ := (ih₂ hbits.2).1 u hru
    exact ⟨y, (hu.seq hy).mono (by nlinarith), hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩
  | branch_pos ht _ ih =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, nofun, nofun⟩
    obtain ⟨u, hu, hru, hmu, h1, hiff⟩ :=
      compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hr
    obtain ⟨y, hy, hry, hmy⟩ := (ih hbits.1).1 u hru
    exact ⟨y, (hu.seq (ExecBounded.branch_pos (by simp [h1, hiff.mpr ht]) hy)).mono
      (by rw [Nat.mul_add, Nat.mul_one]; omega),
      hry, fun a ha => (hmy a ha).trans (by rw [hmu])⟩
  | branch_neg ht _ ih =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, nofun, nofun⟩
    obtain ⟨u, hu, hru, hmu, h1, hiff⟩ :=
      compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hr
    obtain ⟨y, hy, hry, hmy⟩ := (ih hbits.2).1 u hru
    exact ⟨y, (hu.seq (ExecBounded.branch_neg (by simp [h1, mt hiff.mp ht]) hy)).mono
      (by rw [Nat.mul_add]; omega),
      hry, fun a ha => (hmy a ha).trans (by rw [hmu])⟩
  | @loop_exit t body a ht =>
    have hinner : ∀ tgt, MultiRel r d base S w₁ w₂ a tgt → tgt.regs (multiOneReg r d) = 1 →
        (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
        ∃ y m, m + (6 * d + 5) ≤ K * 2 ∧
          ExecBoundedExact w₂ (base + packedWords S w₁ w₂)
            (.loop (.eq (multiCondReg r d) (multiOneReg r d))
              (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r d t)))
            tgt y m ∧ MultiRel r d base S w₁ w₂ a y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
      fun tgt hr h1 hiff =>
        ⟨tgt, 2, by omega, ExecBoundedExact.loop_exit (by simp [h1, mt hiff.mp ht]), hr, fun _ _ =>
          rfl⟩
    refine ⟨fun tgt hr => ?_, fun _ _ h => by cases h; exact hinner, nofun⟩
    obtain ⟨u, hu, hru, hmu, h1, hiff⟩ :=
      compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hr
    obtain ⟨y, m, hm, he, hry, hmy⟩ := hinner u hru h1 hiff
    exact ⟨y, (hu.seq ⟨m, le_rfl, he⟩).mono (by omega), hry, fun a ha =>
      (hmy a ha).trans (by rw [hmu])⟩
  | @loop_iter t body a b z n₀ m₀ ht _ _ ihb ihl =>
    simp only [maxConstBits] at hbits
    have hinner : ∀ tgt, MultiRel r d base S w₁ w₂ a tgt → tgt.regs (multiOneReg r d) = 1 →
        (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
        ∃ y m, m + (6 * d + 5) ≤ K * (n₀ + m₀ + 2) ∧
          ExecBoundedExact w₂ (base + packedWords S w₁ w₂)
            (.loop (.eq (multiCondReg r d) (multiOneReg r d))
              (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r d t)))
            tgt y m ∧ MultiRel r d base S w₁ w₂ z y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
      intro tgt hr h1 hiff
      obtain ⟨u, ⟨s₀, hs₀, he₀⟩, hru, hmu⟩ := (ihb hbits).1 tgt hr
      obtain ⟨v, ⟨s₁, hs₁, he₁⟩, hrv, hmv, hv1, hviff⟩ :=
        compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hru
      obtain ⟨y, s₂, hs₂, he₂, hry, hmy⟩ := (ihl hbits).2.1 _ _ rfl v hrv hv1 hviff
      exact ⟨y, s₀ + s₁ + s₂ + 2, by dsimp only [K, d] at *; linarith,
        ExecBoundedExact.loop_iter (by simp [h1, hiff.mpr ht]) (he₀.seq he₁) he₂, hry,
        fun addr ha => (hmy addr ha).trans (by rw [hmv]; exact hmu addr ha)⟩
    refine ⟨fun tgt hr => ?_, fun _ _ h => by cases h; exact hinner, nofun⟩
    obtain ⟨u, ⟨su, hsu, heu⟩, hru, hmu, h1, hiff⟩ :=
      compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hr
    obtain ⟨y, m, hm, he, hry, hmy⟩ := hinner u hru h1 hiff
    exact ⟨y, ⟨su + m, by dsimp only [K, d] at *; linarith, heu.seq he⟩, hry,
      fun addr ha => (hmy addr ha).trans (by rw [hmu])⟩
  | @loopUntil_exit t body a ht =>
    have hinner : ∀ tgt, MultiRel r d base S w₁ w₂ a tgt → tgt.regs (multiOneReg r d) = 1 →
        (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
        ∃ y m, m + (6 * d + 5) ≤ K * 1 ∧
          ExecBoundedExact w₂ (base + packedWords S w₁ w₂)
            (.loopUntil (.eq (multiCondReg r d) (multiOneReg r d))
              (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r d t)))
            tgt y m ∧ MultiRel r d base S w₁ w₂ a y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
      fun tgt hr h1 hiff =>
        ⟨tgt, 1, by omega, ExecBoundedExact.loopUntil_exit (by simp [h1, hiff.mpr ht]), hr,
          fun _ _ => rfl⟩
    refine ⟨fun tgt hr => ?_, nofun, fun _ _ h => by cases h; exact hinner⟩
    obtain ⟨u, hu, hru, hmu, h1, hiff⟩ :=
      compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hr
    obtain ⟨y, m, hm, he, hry, hmy⟩ := hinner u hru h1 hiff
    exact ⟨y, (hu.seq ⟨m, le_rfl, he⟩).mono (by omega), hry, fun addr ha =>
      (hmy addr ha).trans (by rw [hmu])⟩
  | @loopUntil_iter t body a b z n₀ m₀ ht _ _ ihb ihl =>
    simp only [maxConstBits] at hbits
    have hinner : ∀ tgt, MultiRel r d base S w₁ w₂ a tgt → tgt.regs (multiOneReg r d) = 1 →
        (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
        ∃ y m, m + (6 * d + 5) ≤ K * (n₀ + m₀ + 2) ∧
          ExecBoundedExact w₂ (base + packedWords S w₁ w₂)
            (.loopUntil (.eq (multiCondReg r d) (multiOneReg r d))
              (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r d t)))
            tgt y m ∧ MultiRel r d base S w₁ w₂ z y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
      intro tgt hr h1 hiff
      obtain ⟨u, ⟨s₀, hs₀, he₀⟩, hru, hmu⟩ := (ihb hbits).1 tgt hr
      obtain ⟨v, ⟨s₁, hs₁, he₁⟩, hrv, hmv, hv1, hviff⟩ :=
        compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hru
      obtain ⟨y, s₂, hs₂, he₂, hry, hmy⟩ := (ihl hbits).2.2 _ _ rfl v hrv hv1 hviff
      exact ⟨y, s₀ + s₁ + s₂ + 2, by dsimp only [K, d] at *; linarith,
        ExecBoundedExact.loopUntil_iter (by simp [h1, mt hiff.mp ht]) (he₀.seq he₁) he₂, hry,
        fun addr ha => (hmy addr ha).trans (by rw [hmv]; exact hmu addr ha)⟩
    refine ⟨fun tgt hr => ?_, nofun, fun _ _ h => by cases h; exact hinner⟩
    obtain ⟨u, ⟨su, hsu, heu⟩, hru, hmu, h1, hiff⟩ :=
      compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) hw₂ _ hr
    obtain ⟨y, m, hm, he, hry, hmy⟩ := hinner u hru h1 hiff
    exact ⟨y, ⟨su + m, by dsimp only [K, d] at *; linarith, heu.seq he⟩, hry,
      fun a ha => (hmy a ha).trans (by rw [hmu])⟩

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

private theorem castAdd_ne_natAdd' {m n : ℕ} (a : Fin m) (b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd m b := fun h => by
  have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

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

private theorem isRegOnlyCode_rename {m n : ℕ} (f : Fin m → Fin n) (c : Code .exact m)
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
    | zero => exact ⟨x, execSkip.mono (by omega), hxb, rfl, hrel, fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hub, hum, hru, huj⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      obtain ⟨v₁, hv₁, hrv₁, hmv₁, hmap₁, _⟩ :=
        copyToScratch_exec (L := 0) (by omega : 9 + d ≤ _) hru i
      let u₁ := v₁.extend (Fin.castAdd r) u
      have hu₁ : ExecWithin w₂ ((copyToScratch r d i 9 (by omega)).rename (Fin.castAdd r)) u u₁ (d +
        1) :=
        hv₁.toExecWithin.rename (Fin.castAdd_injective _ _)
      let hmA : d + 9 ≤ 7 * d + 14 := by omega
      have hma : (assembleIn d).map (v₁.comap (scratchEmbed r d _ hmA)).regs =
          (multiLimbList r d i).map (u.comap (Fin.castAdd r)).regs :=
        (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) v₁).trans hmap₁
      obtain ⟨z, hz, _, _, hzout, hzm, _⟩ := assembleLimbsCode_exec hw₂
        (v₁.comap (scratchEmbed r d _ hmA)) (bounded_of_map_eq hma (hru.limbs_bounded i))
      have hcomp : u₁.comap (Fin.castAdd r ∘ scratchEmbed r d _ hmA) =
          v₁.comap (scratchEmbed r d _ hmA) := by
        apply Data.ext
        · funext l; exact (Fin.castAdd_injective (multiRegs r d) r).extend_apply v₁.regs u.regs _
        · rfl
      let fA := Fin.castAdd r ∘ scratchEmbed r d _ hmA
      have hfA : Function.Injective fA :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      let u₂ := z.extend fA u₁
      have hu₂ : ExecWithin w₂ ((assembleLimbsCode d).rename fA) u₁ u₂ (9 * d + 15) :=
        (hcomp ▸ hz).rename hfA
      have hsrc_fit : Fits w₂ (src.regs i) := (hrel.src_regs_lt i).mono hle
      have hsrc_le : src.regs i ≤ 2 ^ w₂ - 1 := by unfold Fits at hsrc_fit; omega
      have hu₂_5 : u₂.regs (Fin.castAdd r (multiScratch r d ⟨5,
        by dsimp [multiScratchCount]; omega⟩)) =
          src.regs i := by
        change Function.extend fA z.regs u₁.regs (fA (assembleOut d)) = src.regs i
        rw [hfA.extend_apply, hzout, (value_of_map_eq hma).trans (hru.reg_eq i),
          Nat.min_eq_left hsrc_le]
      let y := u₂.set (Fin.natAdd (multiRegs r d) i) (src.regs i)
      have hcp := copyEqW (w := w₂) (d := Fin.natAdd (multiRegs r d) i) hu₂_5
      have hall : ExecWithin w₂ (unpackPrefixRegs r d (k + 1) hk) x y ((k + 1) * (10 * d + 17)) :=
        (hu.seq (hu₁.seq (hu₂.seq hcp))).mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
      have hlow : ∀ l : Fin (multiRegs r d), l.val < r * d + 2 → y.regs (Fin.castAdd r l) =
        v₁.regs l := by
        intro l hl
        simp only [y, u₂, u₁, Data.set_regs, Function.update_of_ne (castAdd_ne_natAdd' _ _),
          Data.extend]
        rw [Function.extend_apply' _ _ _ (fun ⟨m, hm⟩ => by
              have : r * d + 4 + m.val = l.val := congrArg Fin.val hm; omega),
          (Fin.castAdd_injective _ _).extend_apply]
      refine ⟨y, hall, hall.bounded hxb, hzm.trans (hmv₁.trans hum),
        multiRel_frame_ge hrv₁ ⟨fun l => (hall.bounded hxb).1 _, (hall.bounded hxb).2⟩ hlow hzm,
        fun j hj => ?_⟩
      by_cases hjk : j = i
      · subst hjk; simp [y]
      · have hne : Fin.natAdd (multiRegs r d) j ≠ Fin.natAdd (multiRegs r d) i := fun h =>
          hjk (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega))
        simp only [y, u₂, u₁, Data.set_regs, Function.update_of_ne hne, Data.extend]
        rw [Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => castAdd_ne_natAdd' _ _ h),
          Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => castAdd_ne_natAdd' _ _ h)]
        exact huj j (by have := Fin.val_ne_of_ne hjk; dsimp [i] at this; omega)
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
      exact ⟨x, execSkip.mono (by omega), hxb, rfl,
        by simpa [bidirSingleMap, singleBaseReg] using hrel.base_eq,
        by simpa [bidirSingleMap, singleWidthReg] using hrel.width_eq,
        fun j => by simpa [bidirSingleMap, singleReg, j.isLt] using hrel.reg_eq j,
        fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hub, hum, hubase, huw, hulane, hulimb⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      let u₁ := u.set (Fin.castAdd r (multiScratch r d ⟨4,
        by dsimp [multiScratchCount]; omega⟩)) (src.regs i)
      let hmS : d + 5 ≤ 7 * d + 14 := by omega
      let fS := Fin.castAdd r ∘ scratchEmbed r d _ hmS
      have hfS : Function.Injective fS :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d (u₁.comap fS)
        (by simpa [fS, scratchEmbed, u₁, multiScratch] using hulane i ▸ hub.1 (Fin.natAdd _ i))
      let u₂ := z.extend fS u₁
      have hu₂ : ExecWithin w₂ ((splitWordCode d).rename fS) u₁ u₂ (2 * d + 6) := hz.rename hfS
      obtain ⟨v, hv, hvm, hvout, hvfr⟩ := copyBank_exec (scratchSlice r d 5 d (by omega))
        (multiLimb r d i) (multiScratch r d ⟨0,
          by dsimp [multiScratchCount]; omega⟩) (multiLimb_injective r d i)
        (fun a b he => by
          have hlt := multiLimb_lt r d i b
          have : r * d + 4 + 5 + a.val = (multiLimb r d i b).val := congrArg Fin.val he; omega)
        w₂ (u₂.comap (Fin.castAdd r))
      let y := v.extend (Fin.castAdd r) u₂
      have hcp := copyEqW (w := w₂)
        (d := Fin.castAdd r (multiScratch r d ⟨4, by dsimp [multiScratchCount]; omega⟩)) (hulane i)
      have hall : ExecWithin w₂ (packPrefixRegs r d (k + 1) hk) x y ((k + 1) * (3 * d + 8)) :=
        (hu.seq (hcp.seq (hu₂.seq (hv.rename (Fin.castAdd_injective _ _))))).mono
          (by rw [Nat.add_mul, Nat.one_mul]; omega)
      have hcast := (Fin.castAdd_injective (multiRegs r d) r).extend_apply v.regs u₂.regs
      have hmap_i : (multiLimbList r d i).map (y.comap (Fin.castAdd r)).regs =
          (splitWordOut d).map z.regs := by
        apply List.ext_getElem
        · simp only [List.length_map, multiLimbList, splitWordOut, registers, List.length_ofFn]
        · intro m hm₁ _
          have hm : m < d := by simpa [multiLimbList] using hm₁
          simp only [splitWordOut, multiLimbList, registers, List.getElem_map, List.getElem_ofFn,
            Data.comap_regs, y, Data.extend]
          rw [(Fin.castAdd_injective (multiRegs r d) r).extend_apply, hvout]
          exact (show (u₂.comap (Fin.castAdd r)).regs (scratchSlice r d 5 d (by omega) ⟨m, hm⟩) =
            Function.extend fS z.regs u₁.regs (fS ⟨4 + 1 + m, by omega⟩) from
            congrArg (Function.extend fS z.regs u₁.regs) (Fin.ext (by
              simp only [fS, Function.comp_apply, scratchEmbed, scratchSlice, 
                Fin.val_castAdd]; omega))).trans (hfS.extend_apply z.regs u₁.regs ⟨4 + 1 + m,
                  by omega⟩)
      have hmod : src.regs i % radix w₂ ^ d = src.regs i :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le (hrel.src_regs_lt i) hcap2)
      refine ⟨y, hall, hall.bounded hxb, hvm.trans (hzm.trans hum), ?_, ?_, fun j => ?_, fun j hj =>
        ?_⟩
      · have hnb : ∀ l, multiLimb r d i l ≠ multiBaseReg r d := fun l hl => by
          have hlt := multiLimb_lt r d i l
          have : (multiLimb r d i l).val = r * d := congrArg Fin.val hl; omega
        change Function.extend (Fin.castAdd r) v.regs u₂.regs (Fin.castAdd r (multiBaseReg r d)) =
          base
        rw [hcast, hvfr _ hnb]
        change Function.extend fS z.regs u₁.regs (Fin.castAdd r (multiBaseReg r d)) = base
        rw [Function.extend_apply' _ _ _ (fun ⟨m, h⟩ => by
          have : r * d + 4 + m.val = r * d := congrArg Fin.val h; omega)]
        exact (Function.update_of_ne (fun h => by
          have : r * d = r * d + 4 + 4 := congrArg Fin.val h; omega) _ _).trans hubase
      · have hnw : ∀ l, multiLimb r d i l ≠ multiWidthReg r d := fun l hl => by
          have hlt := multiLimb_lt r d i l
          have : (multiLimb r d i l).val = r * d + 1 := congrArg Fin.val hl; omega
        change Function.extend (Fin.castAdd r) v.regs u₂.regs (Fin.castAdd r (multiWidthReg r d)) =
          w₁
        rw [hcast, hvfr _ hnw]
        change Function.extend fS z.regs u₁.regs (Fin.castAdd r (multiWidthReg r d)) = w₁
        rw [Function.extend_apply' _ _ _ (fun ⟨m, h⟩ => by
          have : r * d + 4 + m.val = r * d + 1 := congrArg Fin.val h; omega)]
        exact (Function.update_of_ne (fun h => by
          have : r * d + 1 = r * d + 4 + 4 := congrArg Fin.val h; omega) _ _).trans huw
      · simp only [y, u₂, u₁, Data.extend]
        rw [Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => castAdd_ne_natAdd' _ _ h),
          Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => castAdd_ne_natAdd' _ _ h)]
        exact (Function.update_of_ne (Ne.symm (castAdd_ne_natAdd' _ _)) _ _).trans (hulane j)
      · by_cases hji : j = i
        · subst hji
          exact ⟨bounded_of_map_eq hmap_i hzb,
            by simpa [fS, scratchEmbed, u₁, multiScratch,
              hmod] using (value_of_map_eq hmap_i).trans hzval⟩
        · have hjeq : ∀ a ∈ multiLimbList r d j, (y.comap (Fin.castAdd r)).regs a =
              (u.comap (Fin.castAdd r)).regs a := fun a ha => by
            obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
            have hlt := multiLimb_lt r d j l
            change Function.extend (Fin.castAdd r) v.regs u₂.regs (Fin.castAdd r (multiLimb r d j
              l)) = _
            rw [hcast, hvfr _ fun m => multiLimb_ne_of_ne r d (Ne.symm hji) m l]
            change Function.extend fS z.regs u₁.regs (Fin.castAdd r (multiLimb r d j l)) = _
            rw [Function.extend_apply' _ _ _ (fun ⟨m, h⟩ => by
              have : r * d + 4 + m.val = (multiLimb r d j l).val := congrArg Fin.val h; omega)]
            exact Function.update_of_ne (fun h => by
              have : (multiLimb r d j l).val = r * d + 4 + 4 := congrArg Fin.val h; omega) _ _
          obtain ⟨hbj, hvj⟩ := hulimb j (by have := Fin.val_ne_of_ne hji; dsimp [i] at this; omega)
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
